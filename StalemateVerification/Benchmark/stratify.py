from cases import *
import random,sys,subprocess as sp,time,resource,json,concurrent.futures as cf
from collections import defaultdict
BINS=[0,100,1000,10000,100000,1000000,1500000,4000000,10000000,100000000,10**10]
N=[80,100,64,40,20,12,5,5,2,2,1]
def band(c):return next(j for j,b in enumerate(BINS) if c<=b)
def scheme():
 groups=defaultdict(list);rng=random.Random(1952)
 for n,i,c,r in records():groups[(n,band(c))].append((n,i,c,r))
 for (n,j),xs in sorted(groups.items()):
  choices=rng.sample(xs,min(N[j],len(xs))) if j<10 else [max(xs,key=lambda x:x[2])]
  yield n,j,xs,choices
def runone(pair):
 n,j,items,sel=pair
 if j==10:return
 raw=''.join(f"{n} {i} {r}\n" for n,i,c,r in sel)
 target=here/f'strata/b{n}_{j:02d}'
 s=sp.run([here/'timed','tables'],input=raw,capture_output=True,check=True,text=True).stdout
 target.with_suffix('.txt').write_text(s)
 start=time.monotonic()
 with open(target.with_suffix('.log'),'w') as out,open(target.with_suffix('.err'),'w') as err:
  p=sp.Popen([here/'bitbench',target.with_suffix('.txt')],stdout=out,stderr=err)
  _,status,usage=__import__('os').wait4(p.pid,0)
  p.returncode=status
  assert status==0, (n,j,status)
 stats=dict(plies=n,band=j,sample=len(sel),population=len(items),sample_hist=sum(x[2] for x in sel),total_hist=sum(x[2] for x in items),user=usage.ru_utime,system=usage.ru_stime,wall=time.monotonic()-start,peakKB=usage.ru_maxrss)
 target.with_suffix('.json').write_text(json.dumps(stats))
 print(n,j,len(sel),stats["sample_hist"],round(stats["user"],2),flush=True)
if __name__=="__main__":
 (here/'strata').mkdir(exist_ok=True)
 tasks=list(scheme())
 with cf.ThreadPoolExecutor(int(sys.argv[1])) as pool:list(pool.map(runone,tasks))
