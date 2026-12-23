"""Compile the three model executables from Lean sources without existing objects."""
from pathlib import Path
import os,subprocess as sp,re,concurrent.futures as cf,sys
root=Path(__file__).resolve().parent
out=root/'.native'
out.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_PATH=str(out))
workers=int(sys.argv[1]) if __name__=='__main__' and len(sys.argv)>1 else 3
sources={f.stem:f for d in [root,root.parent/'Lean'] for f in d.glob('*.lean')}
def deps(name):
 return set(re.findall(r'^import (\w+)',sources[name].read_text(),re.M))-{'Std','Lean','Init'}
def required(m):
 done=set()
 def rec(name):
  if name in done:return
  done.add(name)
  for child in deps(name):rec(child)
 rec(m)
 return done
def build(name):
 p=sources[name]
 sp.run(['lean','-DwarningAsError=true','-j1','-s','262144','-o',out/(name+'.olean'),'-c',out/(name+'.c'),p.name],cwd=p.parent,env=env,check=True,stdout=sp.DEVNULL)
 sp.run(['leanc','-O3','-c',name+'.c','-o',name+'.o'],cwd=out,env=env,check=True)
 print(name,flush=True)
def main():
 targets={'ModelBench':'modelbench','Heavy':'heavy','RestartBench':'restartbench'}
 remain=set().union(*(required(k) for k in targets))
 dep={m:deps(m) for m in remain}
 done=set()
 live={}
 with cf.ThreadPoolExecutor(workers) as pool:
  while remain or live:
   for name in sorted(m for m in remain if dep[m]<=done)[:workers-len(live)]:
    live[pool.submit(build,name)]=name
    remain.remove(name)
   if not live:raise ValueError('Dependency cycle')
   for f in cf.wait(live,return_when=cf.FIRST_COMPLETED).done:
    f.result()
    done.add(live.pop(f))
 for k,exe in targets.items():
  sp.run(['leanc','-O3','-o',root/exe,*[m+'.o' for m in sorted(required(k))]],cwd=out,env=env,check=True)
if __name__=='__main__':main()
