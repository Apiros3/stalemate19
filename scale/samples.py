"""Produce deterministic control sets and optional full inputs from the saved archives."""
import gzip,sys,random,json
from pathlib import Path
from build import core,here
def inputs():
    meta={}
    with gzip.open(core/'Benchmark/fresh.tsv.gz','rt') as f:
        next(f)
        for line in f:
            n,i,_,memo,v,t=map(int,line.split())
            meta[n,i]=(memo,v,t)
    for n in (17,18):
        with gzip.open(core/f'Cpp/cases{n}.txt.gz','rt') as f:
            for i,line in enumerate(f,1):
                raw=' '.join(line.split())
                assert len(raw.split())==23
                yield n,i,*meta.pop((n,i)),raw
    assert not meta
def samples(full=False):
    out=here/'inputs'
    out.mkdir(exist_ok=True)
    def write(tag,rs):
        assert rs and len({r[0] for r in rs})==1
        p=out/(tag+'.txt')
        p.write_text(''.join(r[-1]+'\n' for r in rs))
        ids=[r[1] for r in rs]
        obj={'window':rs[0][0],'rows':len(rs),'memo':sum(r[2] for r in rs),
             'visits':sum(r[3]+r[2]*1500000 for r in rs),
             'cpp_us':sum(r[4] for r in rs),'indices':ids}
        (out/(tag+'.json')).write_text(json.dumps(obj)+'\n')
        print(tag,len(rs),obj['visits'])
    x=list(inputs())
    for n in (17,18):
        rs=[r for r in x if r[0]==n]
        if full:write('full'+str(n),rs)
        rng=random.Random(34607+n)
        easy=[r for r in rs if 1<=r[3]<=3]
        rng.shuffle(easy)
        mixed=[r for r in rs if 0<=r[3]<=50]
        rng.shuffle(mixed)
        whole=rs.copy();rng.shuffle(whole)
        for k in (1,8,32,128,512):
            write(f'mix{n}_{k}',mixed[:k])
        for k in (1,8,32,128):
            write(f'easy{n}_{k}',easy[:k])
        write(f'uniform{n}',whole[:512])
        write(f'pilot{n}',whole[:64])
        write(f'proof{n}',easy[:8]+[next(r for r in mixed if r[3]==0)]+
            [next(r for r in mixed if r[3]>10)])
        promo=[r for r in rs if any(64<=int(v)<128 for v in r[-1].split()[8:16])]
        if promo:write('promo'+str(n),promo)
        if n==18:
            write('retry18',[min((r for r in rs if r[2]),key=lambda r:r[3])])
            write('large18',[max(rs,key=lambda r:r[3])])
        write(f'controls{n}',[r for r in rs if r[1] in ((41,384) if n==17 else (608,634))])
if __name__=='__main__':samples('--full' in sys.argv)
