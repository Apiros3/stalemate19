from pathlib import Path
import subprocess as sp,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent.parent/'scale'))
from build import expand,out,env
for n in sys.argv[1:]:
    args=['lean','-j1','-s','131072','-DwarningAsError=true','-c',n+'.c',n+'.lean']
    sp.run(args,env=env,cwd=here,check=True)
    args=['leanc','-O3','-fno-semantic-interposition','-DNDEBUG','-o',n,n+'.c',*[out/(m+'.o') for m in sorted(expand(['ScanCombined']))]]
    sp.run(args,env=env,cwd=here,check=True)
