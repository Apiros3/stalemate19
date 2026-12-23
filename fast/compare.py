"""Matched native DFS runs. Run from this directory with unmodified original archives."""
from pathlib import Path
import os,sys,subprocess as sp,time,json,hashlib,concurrent.futures as cf,gzip,random
from collections import defaultdict
b=Path(__file__).resolve().parent
src=b.parent/'StalemateVerification/Benchmark'
sys.path.insert(0,str(src))
import stratify as st
def table(group):
 if group=='control':return (src/'moderate').read_bytes()
 if group=='first':return (src/'largest').read_bytes()
 if group=='second':return (src/'second.txt').read_bytes()
 if group=='sample':return b''.join((out/('band%d-%02d.txt'%(n,j))).read_bytes() if j!=10 else table('first') for n,j,pop,sel in st.scheme())
 for n,j,pop,sel in st.scheme():
  if group=='band%d-%02d'%(n,j):
   assert j!=10
   data=''.join(f"{n} {i} {s}\n" for n,i,c,s in sel)
   return sp.check_output([src/'timed','tables'],input=data.encode())
 raise ValueError(group)
def run(key,cmd,inp,file):
 t=time.monotonic()
 with open(inp,'rb') as fin,open(file,'wb') as f:
  args=[cmd] if key=='cpp' else [cmd,inp]
  p=sp.Popen(args,stdin=fin,stdout=f,stderr=sp.PIPE)
  _,status,usage=os.wait4(p.pid,0)
  p.returncode=os.waitstatus_to_exitcode(status)
  if status:raise ValueError(p.stderr.read())
  stats={'cpu':usage.ru_utime+usage.ru_stime,'wall':time.monotonic()-t,'peakKiB':usage.ru_maxrss}
 expected=[]
 for z in inp.read_text().splitlines():
  x=list(map(int,z.split()))
  assert len(x)==414
  expected.append(x[:4]+x[-2:])
 results=[list(map(int,z.split())) for z in file.read_text().splitlines()]
 assert [z[:6] for z in results]==expected
 stats.update(nodes=sum(z[5] for z in results),ns=sum(z[7] for z in results),calls=len(results))
 return stats
def bench(group):
 inp=out/(group+'.txt')
 if not inp.exists():inp.write_bytes(table(group))
 benches=[('cpp',b/'reference'),('lean',exe)]
 if baseline:benches.append(('old',src/'bitbench'))
 stats=dict()
 for key,cmd in benches:
  stats[key]=run(key,cmd,inp,out/(group+'.'+key+'.log'))
 stats['input_sha256']=hashlib.sha256(inp.read_bytes()).hexdigest()
 (out/(group+'.json')).write_text(json.dumps(stats))
 print(group, stats['lean']['nodes'],round(stats['cpp']['ns']/1e9,4),round(stats['lean']['ns']/1e9,4),round(stats['lean']['ns']/max(1,stats['cpp']['ns']),3),flush=True)
if __name__=='__main__':
 out=Path(sys.argv[1]).resolve()
 out.mkdir(exist_ok=True)
 exe=Path(sys.argv[2]).resolve()
 baseline=os.getenv('BASELINE','0')=='1'
 groups=sys.argv[4:]
 if groups==['bands']:groups=['band%d-%02d'%(n,j) for n,j,pop,sel in st.scheme() if j!=10][::-1]
 with cf.ThreadPoolExecutor(int(sys.argv[3])) as pool:
  list(pool.map(bench,groups))
