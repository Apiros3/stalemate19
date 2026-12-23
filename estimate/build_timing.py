"""Build diagnostics only. These executables are independent of the proof files."""
from pathlib import Path
import sys,subprocess as sp
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'rapid'))
import build_speed as build
for name in ['Timing','Recheck','Independent']:
    build.allfiles[name]=here/(name+'.lean')
    obj={}
    build.make(name,obj)
    sp.run(['leanc','-O3','-o',here/name,'timer.c',*obj.values()],check=True,cwd=here,env=build.env)
