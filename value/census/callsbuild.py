from pathlib import Path
import subprocess as sp,sys,os
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent.parent/'scale'))
from build import expand,out,env
env=dict(env,LEAN_PATH=str(here)+os.pathsep+env['LEAN_PATH'])
objs=[]
for n in ['SpeedPrice','SpeedCalls','CallsProfile']:
 src=here if n=='CallsProfile' else here.parent
 sp.run(['lean','-j1','-s','131072','-DwarningAsError=true','-c',here/(n+'.c'),'-o',here/(n+'.olean'),n+'.lean'],env=env,cwd=src,check=True)
 sp.run(['leanc','-O3','-fno-semantic-interposition','-DNDEBUG','-c',n+'.c','-o',n+'.o'],env=env,cwd=here,check=True)
 objs.append(n+'.o')
sp.run(['leanc','-O3','-o',n,*objs,*[out/(m+'.o') for m in sorted(expand(['ScanSplit','VFastGrid']))]],env=env,cwd=here,check=True)
