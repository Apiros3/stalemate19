"""Recreate the paired elapsed time logs, including C++-compatible answers."""
import subprocess as sp, os,json,time
from cases import here
for key,source,log in [('largest','largest','largest2.log'),('second','second.txt','second.log')]:
 start=time.monotonic()
 with open(here/log,'w') as fp:
  h=sp.Popen([here/'bitbench',here/source],stdout=fp)
  _,status,usage=os.wait4(h.pid,0)
  h.returncode=os.waitstatus_to_exitcode(status)
  assert h.returncode==0
 stats=dict(user=usage.ru_utime,system=usage.ru_stime,wall=time.monotonic()-start)
 (here/(key+'.json')).write_text(json.dumps(stats))
 print(key,stats,flush=True)
