"""Compile the core Lean modules in dependency order."""
from pathlib import Path
import argparse,concurrent.futures as cf,os,re,sys,subprocess as sp,time
p=Path(__file__).resolve().parent
lean=p/'Lean'
src={x.stem:x for x in lean.glob('*.lean')}
graph={x:set(re.findall(r'^import (\w+)',path.read_text(),re.M))-{'Std','Init','Lean'} for x,path in src.items()}
def main():
    ar=argparse.ArgumentParser(description=__doc__)
    ar.add_argument('--jobs',type=int,default=3)
    args=ar.parse_args()
    if args.jobs<1:ar.error('positive job count required')
    begin=time.monotonic()
    v=sp.check_output(['lean','--version'],text=True,cwd=p)
    print(v.strip(),flush=True)
    if 'version 4.19.0' not in v:raise ValueError('Use Lean 4.19.0')
    obj=p/'.build'
    obj.mkdir(exist_ok=True)
    env=dict(os.environ,LEAN_PATH=str(obj),TMPDIR=str(obj))
    def compile_file(x):
        t=time.monotonic()
        cmd=['lean','-j1','-s','262144','-DwarningAsError=true','-o',str(obj/(x+'.olean'))]
        proc=sp.run(cmd+[x+'.lean'],cwd=lean,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        return proc,time.monotonic()-t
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

if __name__=='__main__':
    main()
