"""Verify archive references, source data, node counts, and control calls.
The script checks records. It doesn't turn runtime results into Lean theorems."""
from estimate import *
def main():
 fx=fresh()
 observed={}
 variants=set()
 source={}
 for n,i,c,r in records():
  source[n,i]=r
  assert fx[n,i][0]==c
  if any(64<=int(z)<128 for z in r.split()[8:16]):variants.add((n,i))
 assert set(source)==set(fx)
 source[19,1]=(cpp/'loyd.txt').read_text().strip()
 print('Archive rows, promotions:',len(fx),len(variants))
 print('Historical, fresh, discarded:',sum(s[0] for s in fx.values()),sum(s[2] for s in fx.values()),sum(s[1] for s in fx.values())*1500000)
 def exported(name):
  seen=[]
  for l in (here/name).read_text().splitlines():
   z=list(map(int,l.split()))
   assert len(z)==414
   n,i,cache,retry=z[:4]
   assert cache in [0,1] and not retry
   assert z[4:27]==list(map(int,source[n,i].split()))
   assert (n,i) not in variants
   if n==19:assert z[-2:]==[1,656193]
   else:
    _,cached,k,_=fx[n,i]
    assert cache<=cached
    assert z[-2:]==([0,k] if cache==cached else [2,1500000])
   seen.append(z)
  return seen
 data=exported('expensive.txt')
 dataLargest=data[-2:]
 for name in ['restarts.txt','cachemore.txt']:exported(name)
 log=check(here/'finalcontrols.log',fx)
 assert set(log)=={tuple(x[:2]) for x in data[:-2]}
 print('Targeted native controls including Loyd, nodes:',len(log),sum(t[3] for ls in log.values() for t in ls))
 def verifyModel(name,inp,v):
  expected=[(x[0],x[1],j,bool(x[-2]),x[-1]) for x in inp for j in v]
  actual=[(int(n),int(i),int(m),yes=='true',int(k)) for n,i,m,yes,k,t in (l.split() for l in (here/name).read_text().splitlines())]
  assert expected==actual
 verifyModel('model3.log',data[:6],[0,1,2])
 verifyModel('heavy.log',data[6:11],[2])
 for name in ['restart','cachemore']:
  table=exported('restarts.txt' if name=='restart' else 'cachemore.txt')
  actual=[list(map(int,l.split()))[:-1] for l in (here/(name+'.log')).read_text().splitlines()]
  assert actual==[x[:3]+x[-2:] for x in table]
 print('Model and restart controls matched.')
 recordsSeen=set()
 bulk=defaultdict(lambda:[0,0,0])
 for f in sorted((here/'bulk').glob('*.log.gz')):
  with gzip.open(f,'rt') as inp:
   for l in inp:
    n,i,cache,retry,status,count,ts,ns=map(int,l.split())
    assert not status and not cache
    assert (n,i,retry) not in recordsSeen
    recordsSeen.add((n,i,retry))
    observed[n,i]=observed.get((n,i),0)+count
    bulk[n][0]+=1-retry
    bulk[n][1]+=1
    bulk[n][2]+=count
 assert observed=={k:s[2] for k,s in fx.items() if k[0]==17 or s[2]<=10000}
 assert {(n,i) for n,i,j in recordsSeen if j}==variants
 for n in [17,18]:print(n,'broad rows/calls/nodes',*bulk[n])
 complete=set(observed)|{x for x in log if x[0]!=19}
 for n,j,items,sel in scheme():
  if j==10:continue
  data=check(here/f'strata/b{n}_{j:02d}.log',fx)
  complete.update(data)
 for label,logfile,calls in [('largest','largest2.log',dataLargest),('second','second.log',exported('second.txt'))]:
  rows=check(here/logfile,fx)
  assert len(rows)==1
  key=next(iter(rows))
  assert [list(key)+list(x[:4]) for x in rows[key]]==[x[:4]+x[-2:] for x in calls]
  complete.update(rows)
  ts=json.loads((here/(label+'.json')).read_text())
  print(label,key,'nodes, wall, CPU seconds',sum(x[3] for x in rows[key]),ts['wall'],round(ts['user']+ts['system'],3))
 print('Distinct native bitboard rows including targeted and stratified calls',len(complete))
 print('Visits covered including cutoffs once per row',sum(fx[k][2]+1500000*fx[k][1] for k in complete))
 print('Five split checks, constant-rate illustration (core-years):',round(148.495/65*sum(k+1500000*b for c,b,k,t in fx.values())/(365.25*86400)))
if __name__=='__main__':main()
