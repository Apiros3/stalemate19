"""Reconcile every official archive index, variant, cutoff, restart and final outcome."""
from pathlib import Path
import sys, json, gzip
d=Path(__file__).resolve().parent
root=d.parent/'StalemateFast' if (d.parent/'StalemateFast').exists() else d.parent
sys.path.insert(0,str(root/'fast'))
import evidence as e
def validate(all_complete=True):
    fx=e.fresh()
    e.fx=fx
    e.variants={(n,i) for n,i,_,s in e.st.records() if any(64<=int(t)<128 for t in s.split()[8:16])}
    small={k for k,v in fx.items() if k[0]==17 or v[2]<=10000}
    broad=[r for f in sorted((root/'fast/broad').glob('*.gz')) for r in e.logs(f)]
    e.validate(broad,small)
    assert e.variants<=small
    heavy=[]
    cpu=0.0
    for f in sorted(d.glob('part*.gz')):
        r=list(e.logs(f))
        s=json.loads(f.with_suffix('.json').read_text())
        assert len(r)==s['calls'] and sum(x[5] for x in r)==s['nodes']
        assert sum(x[7] for x in r)==s['ns']
        heavy.extend(r);cpu+=s['cpu']
    big={(r[0],r[1]) for r in heavy}
    assert small.isdisjoint(big)
    e.validate(heavy,big)
    prev={}
    for line in (root/'fast/broad.log').read_text().splitlines():
        i,r,c,v,t=line.split()
        assert i not in prev
        prev[i]=(int(r),int(c),int(v),float(t))
    assert len(prev)==110 and sum(x[0] for x in prev.values())==len(small)
    assert sum(x[1] for x in prev.values())==len(broad)
    assert sum(x[2] for x in prev.values())==sum(r[5] for r in broad)
    print('Source | unique rows | calls | discarded passes | total visits')
    for label,rows in [('Existing broad sample',broad),('New high-cost replay',heavy),
                       ('17 plies',[r for r in broad+heavy if r[0]==17]),
                       ('18 plies',[r for r in broad+heavy if r[0]==18]),
                       ('Union',broad+heavy)]:
        print(label,len({tuple(x[:2]) for x in rows}),len(rows),sum(x[4]==2 for x in rows),
              sum(x[5] for x in rows),sep=' | ')
    print('Promotion retries on',len(e.variants),'rows.')
    print('New Lean executable process CPU time in seconds',round(cpu,2))
    print('Positive search statuses in the archives',sum(r[4]==1 for r in broad+heavy))
    print('Missing source rows',len(fx.keys()-(small|big)))
    if all_complete:
        assert small|big==fx.keys()
        assert len(fx)==219695 and sum(r[5] for r in broad+heavy)==15275800915
        assert len(list(d.glob('part*.gz')))==200
        cpp=sum(x[3] for x in fx.values())/1e6
        prior=sum(x[3] for x in prev.values())
        print('Earlier sample Lean process CPU seconds',round(prior,3))
        print('Combined process CPU seconds in Lean',round(cpu+prior,2))
        print('Earlier C++ row CPU seconds',round(cpp,2))
        print('Approximate ratio across separate runs',round((cpu+prior)/cpp,3))
        print('Matched the complete row index and reference counts. Native evidence only.')
if __name__=='__main__':validate('--partial' not in sys.argv)
