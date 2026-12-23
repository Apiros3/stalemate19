"""Reconcile native results with the full C++ run, then project native DFS time."""
from compare import *
from holdout import independent
from estimate import fresh
from collections import Counter
def logs(path):
 with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as f:
  for line in f:
   data=list(map(int,line.split()))
   assert len(data)==8 and min(data)>=0
   yield data
def checked(folder,tag):
 d=json.loads((folder/(tag+'.json')).read_text())
 cases=(folder/(tag+'.txt')).read_bytes()
 assert hashlib.sha256(cases).hexdigest()==d['input_sha256']
 expected=[]
 for row in cases.splitlines():
  xs=list(map(int,row.split()))
  assert len(xs)==414
  expected.append(xs[:4]+xs[-2:])
  n,i,k,retry=xs[:4]
  raw=source[n,i].copy()
  if retry:
   for j in range(8,16):
    if 64<=raw[j]<128:
     raw[j]+=192; break
   else:raise ValueError('bad promotion')
  assert xs[4:27]==raw
 tables=[]
 for key in (['cpp','lean','old'] if 'old' in d else ['cpp','lean']):
  t=list(logs(folder/(tag+'.'+key+'.log')))
  assert [x[:6] for x in t]==expected
  assert (len(t),sum(x[5] for x in t),sum(x[7] for x in t))==(d[key]['calls'],d[key]['nodes'],d[key]['ns'])
  tables.append(t)
  for n,i,k,retry,status,ct,_,_ in t:
   if n!=19:combo.add((n,i))
   else:assert status==1 and ct==656193
 print(folder.name,tag,len({tuple(x[:2]) for x in expected}),d['cpp']['nodes'],*[round(d[k]['cpu'],4) for k in ('cpp','lean')],round(d['lean']['cpu']/d['cpp']['cpu'],3))
 return tables
def validate(t,rows):
 seen=defaultdict(list)
 for n,i,k,r,status,ct,_,_ in t:
  seen[n,i].append((k,r,status,ct))
 assert seen.keys()==rows
 for key,calls in seen.items():
  _,cached,visits,_=fx[key]
  promo=key in variants
  assert [x[:2] for x in calls]==[(k,r) for k in range(cached+1) for r in range(1+int(promo))]
  assert sum(x[2]==2 for x in calls)==cached and all(x[2]==0 for x in calls if x[0]==cached)
  for k in range(cached+1):
   assert sum(x[3] for x in calls if x[0]==k)==(visits if k==cached else 1500000)
if __name__=='__main__':
 fx=fresh()
 source={(n,i):list(map(int,row.split())) for n,i,c,row in st.records()}
 variants={k for k,x in source.items() if any(64<=j<128 for j in x[8:16])}
 source[19,1]=list(map(int,(src.parent/'Cpp/loyd.txt').read_text().split()))
 combo=set()
 p=b/'paired'; bands=b/'measures'
 print('Series, dataset, rows, visits, C++ and Lean CPU seconds, ratio')
 cpp,lean=checked(p,'sample')
 groups=list(st.scheme())
 validate(lean,{(n,i) for n,j,items,sel in groups for n,i,c,r in sel})
 before=checked(b/'beforeafter','control')
 prior=json.loads((b/'beforeafter/control.json').read_text())
 print('Old Lean, new Lean CPU seconds and speedup',round(prior['old']['cpu'],3),round(prior['lean']['cpu'],3),round(prior['old']['cpu']/prior['lean']['cpu'],3))
 control=checked(p,'control')[1]
 assert [r[:6] for r in control]==[r[:6] for r in before[2]]
 validate([x for x in control if x[0]!=19],{tuple(x[:2]) for x in control if x[0]!=19})
 validate(checked(p,'second')[1],{(18,40142)})
 for name in ['first','second','control']:checked(bands,name)
 for name in ['original.log']:
  old=list(logs(b/name))
  assert [x[:6] for x in old]==[x[:6] for x in control]
 print('Separate band passes')
 print('Additional rows, separate random draw')
 seen=set()
 extra={}
 originalcount=len(combo)
 for n,j,pop,sels in independent():
  tag='new%d-%02d'%(n,j)
  ids={x[:2] for x in sels}
  assert ids.isdisjoint(combo)
  extra[n,j]=json.loads((b/'holdout'/(tag+'.json')).read_text())
  validate(checked(b/'holdout',tag)[1],ids)
  seen|=ids
 secondcpu=[sum(x[k]['cpu'] for x in extra.values()) for k in ['cpp','lean']]
 print('Held-out aggregate, rows, visits, CPU seconds, ratio',len(seen),sum(x['lean']['nodes'] for x in extra.values()),*map(lambda z:round(z,3),secondcpu),round(secondcpu[1]/secondcpu[0],3))
 work=lambda k:fx[k][2]+fx[k][1]*1500000
 pred=[0,0]; combined=[0,0]; firstonly=[0,0]; volume=0
 for n,j,items,sel in groups:
  ids={(n,i) for n,i,c,r in sel}
  bandtag='first' if j==10 else 'band%d-%02d'%(n,j)
  check=list(logs(bands/(bandtag+'.lean.log')))
  first=json.loads((bands/(bandtag+'.json')).read_text())
  series=[first]+([extra[n,j]] if (n,j) in extra else [])
  validate(check,ids)
  whole=sum(work((n,i)) for n,i,c,r in items)
  volume+=whole
  for z,table in enumerate((cpp,lean)):
   a=[r for r in table if tuple(r[:2]) in ids]
   assert [r[:6] for r in a]==[r[:6] for r in check]
   scale=len(items)/len(sel) if j<=2 else whole/sum(x[5] for x in a)
   pred[z]+=sum(x[7] for x in a)*scale/1e9
   m=['cpp','lean'][z]
   totalvisits=sum(case[m]['nodes'] for case in series)
   firstonly[z]+=first[m]['cpu']*scale
   rate=len(items)/sum(len({tuple(r[:2]) for r in logs(path)}) for path in [bands/(bandtag+'.lean.log')]+([b/'holdout'/('new%d-%02d.lean.log'%(n,j))] if (n,j) in extra else [])) if j<=2 else whole/totalvisits
   combined[z]+=sum(case[m]['cpu'] for case in series)*rate
 print('Separate band CPU projection',*map(lambda a:round(a,1),firstonly),round(firstonly[1]/firstonly[0],3))
 print('Pooled band CPU projection',*map(lambda a:round(a,1),combined),round(combined[1]/combined[0],3))
 print('Archive visits',volume,'paired sample projection, C++ and Lean DFS seconds, ratio',*map(lambda a:round(a,1),pred),round(pred[1]/pred[0],2))
 broad=[r for f in sorted((b/'broad').glob('*.gz')) for r in logs(f)]
 ids={k for k,y in fx.items() if k[0]==17 or y[2]<=10000}
 validate(broad,ids)
 assert variants<=ids
 print('Broad comparison, rows, calls, promotions, visits',len(ids),len(broad),len(variants),sum(x[5] for x in broad))
 combo|=ids
 print('Distinct archive rows and visits checked',len(combo),sum(work(k) for k in combo))
 print('Fractions of rows and visits',round(len(combo)/len(fx),4),round(sum(work(k) for k in combo)/volume,4))
