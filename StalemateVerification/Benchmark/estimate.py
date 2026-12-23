"""Recalculate estimates from original C++ weights and stratified timings."""
from collections import Counter,defaultdict
import sys,statistics,json,math
from stratify import *
def fresh():
 with gzip.open(here/'fresh.tsv.gz','rt') as src:
  assert next(src).strip()=='plies row historical cached finished cpu_us'
  rec={}
  for l in src:
   n,i,c,cache,k,t=map(int,l.split())
   assert (n,i) not in rec and (n==18 or not cache)
   rec[n,i]=(c,cache,k,t)
 return rec
def check(log,fx):
 data=defaultdict(list)
 for l in Path(log).read_text().splitlines():
  n,i,cache,retry,status,visits,setup,ns=map(int,l.split())
  assert status==(1 if n==19 else 0) or (n==18 and status==2 and not cache)
  data[n,i].append((cache,retry,status,visits,setup,ns))
 for key,batch in data.items():
  if key[0]==19:continue
  c,is_cached,count,t=fx[key]
  assert batch[-1][0:1]==(is_cached,) and batch[-1][2]==0
  for cache in range(is_cached+1):
   a=[l for l in batch if l[0]==cache]
   assert [l[1] for l in a] in ([0],[0,1])
   assert sum(l[3] for l in a)==(count if cache==is_cached else 1500000)
  assert sum(l[2]==2 for l in batch)==is_cached
 return data
def summary():
 fx=fresh()
 passes=sum(x[1] for x in fx.values())
 completed=sum(x[2] for x in fx.values())
 full=completed+passes*1500000
 print('C++: rows, changed counts, cached, completed nodes, nodes with cutoffs, cpu seconds')
 print(len(fx),sum(x[0]!=x[2] for x in fx.values()),passes,completed,full,round(sum(x[3] for x in fx.values())/1e6,2))
 print('plies band rows draws sample_nodes population_nodes Lean_CPU_s estimate_s')
 secs=total=sample=draws=0
 rates=[]
 cases=set()
 for n,j,items,sel in scheme():
  if j==10:
   st=json.loads((here/'largest.json').read_text())
   data=check(here/'largest2.log',fx)
  else:
   sub=here/f'strata/b{n}_{j:02d}'
   st=json.loads(sub.with_suffix('.json').read_text())
   data=check(sub.with_suffix('.log'),fx)
  assert set(data)=={(k,i) for k,i,_,_ in sel}
  assert not (cases & set(data))
  cases.update(data)
  cpu=st['user']+st['system']
  def volume(cases):
   return sum(fx[n,i][2]+fx[n,i][1]*1500000 for n,i,c,r in cases)
  nodes=volume(items)
  visits=volume(sel)
  assert visits==sum(l[3] for a in data.values() for l in a)
  assert all(c==fx[n,i][0] for n,i,c,r in items)
  if visits>1_000_000:rates.append(cpu/visits)
  if j<=2:
   pred=cpu*len(items)/len(sel)
  else:
   pred=nodes*cpu/visits
  print(n,j,len(items),len(sel),visits,nodes,round(cpu,4),round(pred,2))
  total+=nodes;sample+=visits;draws+=len(sel);secs+=pred
 assert total==full
 print('draws, nodes sampled, estimated CPU hours',draws,sample,round(secs/3600,3))
 print('large-bin sensitivity (hours using slowest/fastest mean across bins with >1M timed nodes)',round(min(rates)*full/3600,2),round(max(rates)*full/3600,2))
 model=[list(x.split()) for x in (here/'model3.log').read_text().splitlines()]
 m=[sum(int(x[-1]) for x in model if int(x[2])==variant) for variant in range(3)]
 print('model controls, seconds (reference, fused, indexed)',[round(x/1e9,4) for x in m], 'speedup',round(m[0]/m[2],2))
 heavy=[list(x.split()) for x in (here/'heavy.log').read_text().splitlines()]
 visits=sum(int(x[4]) for x in heavy if x[0]!='19')
 cpu=sum(int(x[5]) for x in heavy if x[0]!='19')/1e9
 print('Indexed negative controls, nodes, elapsed seconds, nodes per second',visits,round(cpu,3),round(visits/cpu))
 if (here/'restart.log').exists():
  restart=[list(map(int,l.split())) for l in (here/'restart.log').read_text().splitlines()]
  if (here/"cachemore.log").exists():restart.extend([list(map(int,l.split())) for l in (here/"cachemore.log").read_text().splitlines()])
  for i in range(2):
   t=sum(row[-1] for row in restart if row[2]==i)/1e9
   d=sum(row[-2] for row in restart if row[2]==i)
   if d:print('Indexed restart cache flag, nodes, seconds, rate',i,d,round(t,2),round(d/t))
  if len(restart)>=4:
   bt=sum(row[-2] for row in restart if row[2]==1)
   wall=sum(row[-1] for row in restart if row[2]==1)/1e9
   nt=sum(row[-2] for row in restart if row[2]==0)
   first=sum(row[-1] for row in restart if row[2]==0)/1e9
   cached=sum(x[2] for x in fx.values() if x[1])
   print('Indexed native seconds projected by phase (ordinary, cutoff, memo)')
   amounts=[(full-cached-nt/2*passes)*cpu/visits,passes*first/2,cached*wall/bt]
   print(*map(round,amounts),'days',round(sum(amounts)/86400,2))
if __name__=='__main__':summary()
