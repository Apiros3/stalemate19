"""Fresh Lean verification. Use --compare for the native differential tests."""
from pathlib import Path
import argparse,concurrent.futures as cf,os,re,sys,subprocess as sp,tempfile,time
p=Path(__file__).resolve().parent
lean=p/'Lean'
audit=p/'Audit'
src={x.stem:x for x in lean.glob('*.lean')}
graph={x:set(re.findall(r'^import (\w+)',path.read_text(),re.M))-{'Std','Init','Lean'} for x,path in src.items()}
def main():
    ar=argparse.ArgumentParser(description=__doc__)
    ar.add_argument('--jobs',type=int,default=3)
    ar.add_argument('--compare',action='store_true',help='also build the Lean executable and compare with C++ on the 31-row sample')
    ar.add_argument('--positive',action='store_true',help='also compare the full 19-ply positive control')
    ar.add_argument('--batch',action='store_true',help='also compare 102,852 negative rows')
    ar.add_argument('--prices',action='store_true',help='check wall, task and move prices for every row and queen variant')
    ar.add_argument('--keep',action='store_true',help='keep the verified imports in .build for further checks')
    args=ar.parse_args()
    if args.jobs<1:ar.error('positive job count required')
    begin=time.monotonic()
    v=sp.check_output(['lean','--version'],text=True,cwd=p)
    print(v.strip(),flush=True)
    if 'version 4.19.0' not in v:raise ValueError('Use Lean 4.19.0')
    native=set()
    def include(x):
        if x in native:return
        native.add(x)
        for child in graph[x]:include(child)
    if args.compare or args.batch or args.positive or args.prices:include('Compare')
    if args.prices:include('BlackMoves')
    from contextlib import nullcontext
    if args.keep:(p/'.build').mkdir(exist_ok=True)
    with (nullcontext(str(p/'.build')) if args.keep else tempfile.TemporaryDirectory(dir=p)) as d:
        env=dict(os.environ,LEAN_PATH=d,TMPDIR=d)
        obj=Path(d)
        def compile_file(x):
            t=time.monotonic()
            cmd=['lean','-j1','-s','262144','-DwarningAsError=true','-o',str(obj/(x+'.olean'))]
            if x in native:cmd+=['-c',str(obj/(x+'.c'))]
            proc=sp.run(cmd+[x+'.lean'],cwd=lean,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
            return proc,time.monotonic()-t
        def compile_c(x):
            sp.run(['leanc','-O3','-c',x+'.c','-o',x+'.o'],cwd=obj,env=env,check=True)
        with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            todo=set(graph); live={}; done=set()
            while todo or live:
                for x in sorted(x for x in todo if graph[x]<=done)[:args.jobs-len(live)]:
                    live[pool.submit(compile_file,x)]=x; todo.remove(x)
                if not live:raise ValueError(sorted(todo))
                for future in cf.wait(live,return_when=cf.FIRST_COMPLETED).done:
                    x=live.pop(future)
                    proc,elapsed=future.result()
                    print(f'[{len(done)+1}/{len(graph)}] {x}.lean {elapsed:.2f}s',flush=True)
                    if proc.stdout:print(proc.stdout,end='',flush=True)
                    proc.check_returncode()
                    if 'sorryAx' in proc.stdout:raise ValueError('Unproved obligation')
                    done.add(x)
            print(f'All {len(done)} Lean modules checked in {time.monotonic()-begin:.1f} seconds',flush=True)
            for path in sorted(audit.glob('Price*.lean')):
                print('Checking',path.name,flush=True)
                sp.run(['lean','-j1','-s','65536','-DwarningAsError=true',path.name],cwd=audit,env=env,check=True)
            if not native:return
            list(pool.map(compile_c,sorted(native)))
        sp.run(['leanc','-O3','-o','compare',*[x+'.o' for x in sorted(native)]],cwd=obj,env=env,check=True)
        sp.run(['g++','-std=c++20','-O3','-msse4.2','-I',p/'Cpp/src',audit/'export.cpp','-o',obj/'exportRows'],env=env,check=True)
        def test(name,rows):
            exported=sp.check_output([obj/'exportRows'],input=rows)
            if exported!=(audit/name).read_bytes():raise ValueError(f'C++ differs for {name}')
            sp.run([obj/'compare',audit/name],check=True)
        test('comparison.txt',(audit/'sample.txt').read_bytes())
        sys.dont_write_bytecode=True
        sys.path.insert(0,str(audit))
        from collect import collect
        extra=b'19 '+(p/'Cpp/loyd.txt').read_bytes()
        priceFile=audit/'prices.txt'
        if collect(p/'Cpp/src',(audit/'sample.txt').read_bytes()+extra)!=priceFile.read_bytes():
            raise ValueError("Potential export mismatch")
        sp.run(['lean','-j1','--run','CheckPrices.lean',priceFile],cwd=lean,env=env,check=True)
        sp.run(['lean','-j1','-DwarningAsError=true','--run',audit/'Replay.lean',audit/'positive.txt'],cwd=audit,env=env,check=True)
        if args.prices:
            sp.run([sys.executable,audit/'runtime.py',lean,obj/'Runtime.lean'],cwd=obj,env=env,check=True)
            sp.run(['lean','-j1','-DwarningAsError=true','-c','Runtime.c','Runtime.lean'],cwd=obj,env=env,check=True)
            compile_c('Runtime')
            sp.run(['leanc','-O3','-o','rates','Runtime.o',*[x+'.o' for x in sorted(native-{'Compare'})]],cwd=obj,env=env,check=True)
            sp.run([obj/'rates',priceFile],env=env,check=True)
            sp.run([sys.executable,audit/'fullrates.py',p/'Cpp',obj/'rates',obj,str(args.jobs)],cwd=obj,env=env,check=True)
        if args.positive:test('positive.txt',b'19 '+(p/'Cpp/loyd.txt').read_bytes())
        if args.batch:sp.run([sys.executable,audit/'batch.py',p/'Cpp',str(args.jobs),obj],env=env,check=True)
if __name__=='__main__':main()
