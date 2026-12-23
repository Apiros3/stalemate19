"""Compile the three diagnostic programs with the same native modules as rapid."""
from pathlib import Path
import sys,subprocess as sp
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent.parent/'rapid'))
import build_speed as build
for name in ['RapidProfile','RapidPulse','RapidTail']:
    f=here/(name+'.lean')
    build.allfiles[name]=f
    objects={}
    build.make(name,objects)
    sp.run(['leanc','-O3','-o',here/name,*objects.values()],check=True,cwd=here,env=build.env)
