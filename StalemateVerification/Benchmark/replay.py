import sys, time,subprocess as sp, concurrent.futures as cf
from cases import *
jobs=int(sys.argv[1])
start=time.monotonic()
items=sorted(records(),key=lambda r:-r[2])
tasks=[[] for _ in range(jobs)]
for j,(n,i,c,r) in enumerate(items):tasks[j%jobs].append(f"{n} {i} {r}\n")
def worker(j):
 with open(f'refresh{j}.txt','w') as out:sp.run(['./timed'],input=''.join(tasks[j]),text=True,stdout=out,check=True)
 print(j,time.monotonic()-start,flush=True)
with cf.ThreadPoolExecutor(jobs) as pool:list(pool.map(worker,range(jobs)))
results={}
for j in range(jobs):
 for l in open(f'refresh{j}.txt'):
  n,i,cache,yes,visits,t=map(int,l.split())
  assert not yes and (n,i) not in results
  results[n,i]=(cache,visits,t)
assert len(results)==len(items)
with gzip.open('fresh.tsv.gz','wt') as out:
 print("plies row historical cached finished cpu_us",file=out)
 for n,i,c,r in sorted(items):print(n,i,c,*results[n,i],file=out)
print('cached,finished,cpu_us',list(map(sum,zip(*results.values()))),'wall',time.monotonic()-start)
