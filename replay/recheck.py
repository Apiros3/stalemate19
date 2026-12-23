"""Native replay of the earlier untested band. Input counts are compared only after the DFS."""
from pathlib import Path
import sys,os,concurrent.futures as pool,subprocess as sp,gzip,heapq,json,time
d=Path(__file__).resolve().parent
root=d.parent/'StalemateFast' if (d.parent/'StalemateFast').exists() else d.parent
bench=root/'StalemateVerification/Benchmark'
sys.path.insert(0,str(root/'fast'))
from compare import run,st
def build():
    s=(bench/'timed.cpp').read_text()
    assert s.count('bool ok=s.run(n);')==1
    s=s.replace('int n,row,tar[16];','int n,row,tar[16],cached;long long nodes;')
    s=s.replace('cin>>n>>row','cin>>n>>row>>cached>>nodes')
    s=s.replace('bool ok=s.run(n);','''s.pot.build(s.target,s.kind,s.nreq,s.groups,s.castle,s.spareAll);
      s.aborted=cached&&!pass;
      s.nodes=s.aborted?1500000:nodes;
      bool ok=false;''')
    (d/'export.cpp').write_text(s)
    sp.run(['g++','-std=c++20','-O3','-march=x86-64-v3','-I',str(bench.parent/'Cpp/src'),str(d/'export.cpp'),'-o',str(d/'export')],check=True)
def tasks():
    with gzip.open(bench/'fresh.tsv.gz','rt') as f:
        next(f);meta={}
        for line in f:
            n,i,_,c,t,_=map(int,line.split())
            if n==18 and t>10000:meta[n,i]=c,t
    items=[]
    for n,i,_,r in st.records():
        if (n,i) not in meta:continue
        c,t=meta[n,i]
        assert not any(64<=int(x)<128 for x in r.split()[8:16])
        items.append((t+c*1500000, f'{n} {i} {c} {t} {r}\n'))
    groups=[(0,i,[]) for i in range(200)]
    for size,line in sorted(items,reverse=True):
        a,k,ls=heapq.heappop(groups)
        ls.append(line)
        heapq.heappush(groups,(a+size,k,ls))
    return sorted(groups,reverse=True)
def one(arg):
    count,i,ls=arg
    base=d/f'part{i:03d}'
    if base.with_suffix('.gz').exists() and base.with_suffix('.json').exists():return
    inp=base.with_suffix('.txt');log=base.with_suffix('.log')
    with inp.open('wb') as out:sp.run([d/'export','tables'],input=''.join(ls).encode(),stdout=out,check=True)
    data=run('lean',root/'fast/fast',inp,log)
    assert data['nodes']==count
    with gzip.open(base.with_suffix('.gz'),'wb') as f:f.write(log.read_bytes())
    base.with_suffix('.json').write_text(json.dumps(data)+'\n')
    log.unlink();inp.unlink()
    print(i,len(ls),count,round(data['cpu'],2),round(data['wall'],2),flush=True)
if __name__=='__main__':
    x=tasks()
    print('Extra rows, visits',sum(len(z[2]) for z in x),sum(z[0] for z in x),flush=True)
    build()
    with pool.ThreadPoolExecutor(int(sys.argv[1])) as w:list(w.map(one,x))
