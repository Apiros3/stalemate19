"""Report progress. Visits are archived C++ visit counts for scheduling only."""
import json,sys,gzip
from collections import defaultdict
from samples import core,here
report=here/'allCert.log' if len(sys.argv)==1 else sys.argv[1]
size=int(sys.argv[2]) if len(sys.argv)>2 else 1024
cost=defaultdict(float)
visits=defaultdict(int)
counts=defaultdict(int)
with gzip.open(core/'Benchmark/fresh.tsv.gz','rt') as f:
    next(f)
    for line in f:
        n,i,_,memo,v,t=map(int,line.split())
        if n!=18:continue
        j='Block18L%05d'%((i-1)//size)
        counts[j]+=1
        visits[j]+=memo*1500000+v
        cost[j]+=.027+.00000073*(memo*1500000+v)
done={}
for s in open(report):
    if not s.startswith('{'):continue
    z=json.loads(s)
    j=z.get('name')
    if j in cost:done[j]=z
print('18 plies. Completed',len(done),'of',len(cost),'blocks',sum(counts[j] for j in done),'rows',sum(visits[j] for j in done),'of',sum(visits.values()),'archived visits')
used=sum(r.get('cpu',0) for r in done.values())
est=sum(cost[j] for j in done if 'cpu' in done[j])
rest=[j for j in cost if j not in done]
print('CPU seconds',round(used,2),'predicted CPU seconds left, including active blocks',round(sum(cost[j] for j in rest)*used/est) if est else None)
print('Largest unfinished blocks',[(j,round(cost[j])) for j in sorted(rest,key=cost.get,reverse=True)[:5]])
