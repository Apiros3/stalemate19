"""Time Chess.Cpp.evaluate through a fresh Lean kernel process for each row.

Requires an existing LEAN_PATH containing CppSetup.olean and the compiler on
PATH. Only the Lean process is timed. The C++ export supplies numerical inputs
and a node count for stratification. No C++ outcome is a Lean hypothesis.
"""
import argparse, gzip, json, os, resource, subprocess, time
from pathlib import Path
here = Path(__file__).resolve().parent
def block(k):
    return tuple(map(int,k.split(':')))
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=here.parent,help='Directory containing Audit/export.cpp and Cpp/')
    p.add_argument('--out',type=Path,default=here/'build')
    p.add_argument('--cases',type=block,nargs='+',help='plies:archive_row, one-based')
    p.add_argument('--timeout',type=int,default=120)
    p.add_argument('--memory',type=int,default=1750,help='MiB RSS cutoff on Linux')
    p.add_argument('--fused',action='store_true')
    p.add_argument('--packed',action='store_true')
    p.add_argument("--indexed",action="store_true")
    p.add_argument('--split',action='store_true')
    p.add_argument('--reps',type=int,default=1)
    args=p.parse_args()
    args.out=args.out.resolve()
    args.out.mkdir(exist_ok=True,parents=True)
    exe=args.out/'exportRows'
    subprocess.run(['g++','-std=c++20','-O3','-msse4.2','-I',args.root/'Cpp/src',args.root/'Audit/export.cpp','-o',exe],check=True)
    with open(args.out/'compiler.txt','w') as f:
        subprocess.run(['lean','--version'],stdout=f,check=True)
    cases=args.cases or [(int(k),int(i)) for k,i in (l.split()[:2] for l in (here/'selection.txt').read_text().splitlines() if l and l[0].isdigit())]
    lookup={}
    for n in set(k for k,_ in cases):
        with gzip.open(args.root/f'Cpp/cases{n}.txt.gz','rt') as f:
            for i,s in enumerate(f,1):
                if (n,i) in cases:lookup[n,i]=s
    for n,i in cases:
        s=lookup[n,i]
        assert not any(64<=int(j)<128 for j in s.split()[8:16])
        out=subprocess.check_output([exe],input=f'{n} {s}',text=True)
        assert len(out.splitlines())==1
        a=list(map(int,out.split()))
        assert len(a)==411 and a[0]==n and a[1:24]==list(map(int,s.split())) and a[-2]==0
        k=f'P{n}R{i}'
        code=f'''import CppSetup
namespace Chess.Cpp.KernelBench.{k}
set_option maxRecDepth 200000
set_option maxHeartbeats 200000000

def row : Array Int := #{a[1:24]}
def table : Array Nat := #{a[25:409]}
def proposal (_ : Array Int) : Potential :=
  ⟨{a[24]}, fun k s => table[pieceIndex k*64+index s]?.getD 0⟩

theorem rejected :
    (evaluate proposal row {n}).found=false := by decide +kernel

#print axioms rejected
end Chess.Cpp.KernelBench.{k}
'''
        if args.packed:
            val=a[25:409]
            assert all(0<=v<256 for v in val)
            digits='def digits : Kind → Nat\n'+''.join('  | .'+name+' => '+hex(sum(x<<(j*8) for j,x in enumerate(val[b*64:(b+1)*64])))+'\n' for b,name in enumerate(('rook','knight','bishop','queen','king','pawn')))
            code=code.replace(f'def table : Array Nat := #{val}\n',digits).replace('table[pieceIndex k*64+index s]?.getD 0','(digits k >>> (8 * index s)) % 256')
        if args.split:
            from split import emit
            code=emit(code,n,i,args.out,out,a[-1])
        elif args.indexed:
            code=code.replace('import CppSetup','import IndexedDFS').replace(':= by decide +kernel', ':= by\n  rw [← Indexed.evaluate_eq]\n  decide +kernel')
        elif args.fused:
            code=code.replace('import CppSetup','import FastChildren').replace(':= by decide +kernel', ':= by\n  rw [← Fused.evaluate_eq]\n  decide +kernel')
        path=args.out/(k+'.lean')
        path.write_text(code)
        for rep in range(args.reps):
            procfile=args.out/(k+f'.{rep}.log')
            print('Starting', n,i,a[-1],flush=True)
            before=resource.getrusage(resource.RUSAGE_CHILDREN)
            start=time.monotonic()
            peak=0
            status=None
            with procfile.open('w') as f:
                proc=subprocess.Popen(['lean','-j1','-s','65536','-DwarningAsError=true',path.name],stdout=f,stderr=subprocess.STDOUT,cwd=args.out)
                while proc.poll() is None:
                    now=time.monotonic()
                    try:
                        txt=Path(f'/proc/{proc.pid}/status').read_text()
                        if 'VmRSS:' in txt:
                            peak=max(peak,int(txt.split('VmRSS:')[1].split()[0]))
                    except (OSError,IndexError):pass
                    if peak>args.memory*1024 or now-start>=args.timeout:
                        status='memory' if peak>args.memory*1024 else 'timeout'
                        proc.kill()
                        proc.wait()
                        break
                    time.sleep(.05)
            end=time.monotonic()
            after=resource.getrusage(resource.RUSAGE_CHILDREN)
            cpu=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime
            if status is None:
                log=procfile.read_text()
                status='pass' if proc.returncode==0 and 'rejected' in log and 'sorryAx' not in log else 'error'
            result={'indexed':args.indexed,'split':args.split,'packed':args.packed,'fused':args.fused,'plies':n,'row':i,'cpp_nodes':a[-1],'rep':rep,'status':status,'wall_s':round(end-start,3),'cpu_s':round(cpu,3),'peak_KiB':peak,'returncode':proc.returncode}
            print(json.dumps(result),flush=True)
            with (args.out/'times.jsonl').open('a') as fp:print(json.dumps(result),file=fp)
if __name__=='__main__':main()
