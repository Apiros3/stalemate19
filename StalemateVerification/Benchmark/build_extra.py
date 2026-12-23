"""Compile the executable victim checker with the kernel-checked imports."""
import build_models as m
import os,sys,subprocess as sp,concurrent.futures as cf
from pathlib import Path
base=Path(__file__).resolve().parent
obj=m.out
kernel=base.parent/'.build'
new=base/'.victim'
new.mkdir(exist_ok=True)
def compile_one(x):
 f=m.sources[x]
 dst=new/(x+'.o')
 if (obj/(x+'.o')).exists() or (dst.exists() and dst.stat().st_mtime>f.stat().st_mtime):return
 sp.run(['lean','-j1','-s','131072','-DwarningAsError=true','-c',new/(x+'.c'),f.name],env=dict(os.environ,LEAN_PATH=str(kernel)),cwd=f.parent,stdout=sp.DEVNULL,check=True)
 sp.run(['leanc','-O2','-c',x+'.c','-o',x+'.o'],cwd=new,check=True)
 print(x,flush=True)
if __name__=='__main__':
 targets=m.required(sys.argv[1])
 with cf.ThreadPoolExecutor(int(sys.argv[2])) as pool:list(pool.map(compile_one,sorted(targets)))
 if len(sys.argv)>3:
  objects=[(obj if (obj/(x+'.o')).exists() else new)/(x+'.o') for x in sorted(targets)]
  sp.run(['leanc','-O2','-o',sys.argv[3],*objects],check=True)
