"""Original and optimized timings matched by batch, sampling stride and number."""
from pathlib import Path
from collections import defaultdict
import csv
here=Path(__file__).resolve().parent
base=here.parent.parent/'estimate'
def values(patterns,old):
    out={}
    for tag,pat in patterns.items():
        for p in sorted((base if old else here).glob(pat)):
            with p.open() as f:
                for r in csv.DictReader(f):
                    b=int(r['batch'])
                    if tag=='a' and b==11:continue # superseded incomplete run
                    assert r['ok']=='true'
                    key=(tag,b,int(r['count']),int(r['number']))
                    assert key not in out
                    out[key]=int(r['ns'])/1e9
    return out
a=values(dict(a='c[0-9]*.csv',n='new[0-9]*.csv',r='repeat/b[0-9]*.csv'),True)
b=values(dict(a='a*.csv',n='n.csv',r='r.csv'),False)
assert a.keys()==b.keys(),len(a.keys()^b.keys())
print('group  observations   previous CPU s   current CPU s   ratio')
for tag in ['a','n','r','all']:
    q=[k for k in a if k[0]==tag or tag=='all']
    x=sum(a[k] for k in q);y=sum(b[k] for k in q)
    print('%4s %12d %16.3f %15.3f %7.2f'%(tag,len(q),x,y,x/y))
