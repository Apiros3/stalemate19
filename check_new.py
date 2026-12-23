"""Strict verification of all new modules. Use a checked build of the parent archive."""
import os,subprocess as sp,sys,concurrent.futures as cf,re
from pathlib import Path
root=Path(__file__).resolve().parent
core=root/'StalemateVerification'
archive=Path(os.environ.get('ARCHIVE_IMPORTS',core/'.build')).resolve()
if not (archive/'Verification.olean').is_file():
 sys.exit('Run python3 StalemateVerification/check.py --jobs 4 --keep first.')
out=root/'.checked'
out.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(archive)]),TMPDIR=str(out))
sources=list((core/'Benchmark').glob('Bit*.lean'))
for d in [core/'Generation',root/'fast',root/'memokey',root/'equiv']:sources.extend(d.glob('*.lean'))
modules={p.stem:p for p in sources}
assert len(modules)==len(sources)
deps={name:set(re.findall(r'^import (\w+)',src.read_text(),re.M))&modules.keys() for name,src in modules.items()}
def verify(name):
 f=modules[name]
 r=sp.run(['lean','-j1','-s','131072','-DwarningAsError=true','-o',out/(name+'.olean'),f.name],cwd=f.parent,capture_output=True,text=True,env=env)
 print('Checked' if not r.returncode else 'FAILED',name,flush=True)
 if r.stdout or r.stderr:print(r.stdout+r.stderr,flush=True)
 r.check_returncode()
 assert 'sorryAx' not in r.stdout
done=set()
waiting=set(modules)
running={}
jobs=int(sys.argv[1]) if len(sys.argv)>1 else 4
with cf.ThreadPoolExecutor(jobs) as pool:
 while waiting or running:
  for m in sorted(k for k in waiting if deps[k]<=done)[:jobs-len(running)]:
   running[pool.submit(verify,m)]=m
   waiting.remove(m)
  if not running:raise ValueError(waiting)
  for f in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
   f.result()
   done.add(running.pop(f))
print('Strict verification passed for',len(done),'modules including original BitGeometry, BitBoard and BitSearch.')
