"""Test all 17-ply records and the <=10000-node 18-ply stratum."""
import concurrent.futures as cf, subprocess as sp,sys,os,tempfile,resource,time
from cases import *
from collections import defaultdict
jobs=int(sys.argv[1])
begin=time.monotonic()
(here/'bulk').mkdir(exist_ok=True)
counts={}
with gzip.open(here/'fresh.tsv.gz','rt') as source:
 next(source)
 for row in source:
  n,i,c,cache,k,t=map(int,row.split())
  counts[n,i]=(cache,k)
def work(item):
 j,rows=item
 text=''.join(f"{n} {i} {r}\n" for n,i,c,r in rows)
 with tempfile.TemporaryDirectory(dir=here/'bulk') as d:
  inp=Path(d)/'input'
  with open(inp,'w') as f:sp.run([here/'timed','tables'],input=text,stdout=f,text=True,check=True)
  p=sp.run([here/'bitbench',inp],text=True,capture_output=True)
  if p.returncode:raise ValueError(p.stdout[-200:]+p.stderr[-300:])
  visits=defaultdict(int);calls=defaultdict(int)
  for line in p.stdout.splitlines():
   n,i,cache,retry,status,nodes,a,b=map(int,line.split())
   assert cache==0 and status==0
   calls[n,i]+=1
   visits[n,i]+=nodes
  assert len(visits)==len(rows)
  for n,i,c,r in rows:
   assert (0,visits[n,i])==counts[n,i]
   assert calls[n,i]==1+int(any(64<=int(z)<128 for z in r.split()[8:16]))
  with gzip.open(here/f'bulk/{j:04d}.log.gz','wt') as output:output.write(p.stdout)
  print(j,rows[0][0],len(rows),sum(calls.values()),sum(visits.values()),round(time.monotonic()-begin,2),flush=True)
  return len(rows),sum(calls.values()),sum(visits.values())
items=[]
for n in [17,18]:
 xs=[r for r in records() if n==r[0] and (n==17 or counts[r[:2]][1]<=10000)]
 xs.sort(key=lambda r:-r[2])
 chunks=(len(xs)+1899)//1900
 items.extend(xs[j::chunks] for j in range(chunks))
with cf.ThreadPoolExecutor(jobs) as pool:arr=list(pool.map(work,enumerate(items)))
print('total',*map(sum,zip(*arr)),'wall',time.monotonic()-begin,'children CPU',resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime)
