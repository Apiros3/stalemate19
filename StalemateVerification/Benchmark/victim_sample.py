"""Regenerate control data and measure the numerical checker independently of DFS."""
from stratify import *
import tempfile,os
sys.path.insert(0,str(here.parent/'Audit'))
from collect import collect
def expand(n,i,c,r):
 yield str(n)+' '+r+'\n'
 z=list(map(int,r.split()))
 for k in range(8,16):
  if 64<=z[k]<128:
   z[k]+=192
   yield str(n)+' '+' '.join(map(str,z))+'\n'
   break
def data():
 for n,j,items,sel in scheme():
  yield n,j,len(items),sel
 yield 0,0,0,[x for x in records() if len(list(expand(*x)))==2]
def run(d,target):
 n,j,pop,selected=d
 rows=''.join(l for x in selected for l in expand(*x))
 with tempfile.TemporaryDirectory(dir=here) as tmp:
  src=Path(tmp)/'input'
  src.write_bytes(sp.check_output([target],input=rows.encode()))
  begin=time.monotonic()
  log=Path(tmp)/'out'
  with open(log,'w') as f:
   p=sp.Popen([here/'fullvictim',src,str(len(rows.splitlines()))],stdout=f)
   _,status,usage=os.wait4(p.pid,0)
   p.returncode=os.waitstatus_to_exitcode(status)
   assert p.returncode==0,(n,j,status)
  seconds=usage.ru_utime+usage.ru_stime
  count=len(rows.splitlines())
  assert log.read_text().splitlines()==[f'row {i} OK' for i in range(count)]
  return n,j,pop,len(selected),count,seconds
def report(rows):
 total=0
 for n,j,pop,k,cpurows,time_s in rows:
  if n:total+=time_s*pop/k
 print('Sample configurations and CPU seconds',sum(a[4] for a in rows if a[0]),sum(a[5] for a in rows if a[0]))
 print('Both promotion interpretations, additional configurations',rows[-1][4])
 print('Projected CPU hours on same mix, computed surfaces and numerical audit',total/3600)
if __name__=='__main__':
 if sys.argv[1]=='report':
  rows=json.loads((here/'victim_times.json').read_text())
  assert [(n,j,p,len(s),sum(1 for x in s for _ in expand(*x))) for n,j,p,s in data()]==[tuple(z[:5]) for z in rows]
 else:
  with tempfile.TemporaryDirectory(dir=here) as tmp:
   target=Path(tmp)/'prices'
   collect(cpp/'src',b'',target)
   with cf.ThreadPoolExecutor(int(sys.argv[1])) as pool:
    rows=list(pool.map(lambda d:run(d,target),data()))
  (here/'victim_times.json').write_text(json.dumps(rows,indent=1))
 report(rows)
