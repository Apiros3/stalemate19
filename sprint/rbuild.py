"""Native Lean modules over the two previous layers. The proof itself uses Lean sources."""
from pathlib import Path
import sys,re,os,subprocess as sp
here=Path(__file__).resolve().parent;root=here.parent
sys.path.insert(0,str(root/'rapid'))
import build_speed as base
out=here/'out';out.mkdir(exist_ok=True)
base.env.update(LEAN_PATH=str(out)+os.pathsep+base.env['LEAN_PATH'],TMPDIR=str(out))
files={f.stem:f for d in [here,here/'end',here/'fee',here/'walk',here/'split',here/'promo',here/'rush',here/'rushplan',here/'rushwalk',here/'rushchecks',here/'runner'] for f in d.glob('*.lean')}
def make(name,objs):
 if name in objs:return
 if name not in files:
    base.make(name,objs);return
 src=files[name]
 deps=re.findall(r'^import (\w+)',src.read_text(),re.M)
 for m in deps:make(m,objs)
 obj=out/(name+'.o');objs[name]=obj
 ol=out/(name+'.olean');c=out/(name+'.c')
 if obj.exists() and ol.exists() and min(ol.stat().st_mtime,obj.stat().st_mtime)>max([src.stat().st_mtime]+[objs[m].stat().st_mtime for m in deps]):return
 print('Compiling',name,flush=True)
 base.run(['lean','-s','262144','-j1','-DwarningAsError=true','-o',ol,'-c',c,src.name],src.parent,out/(name+'.log'))
 base.run(['leanc','-fPIC','-O3','-DLEAN_EXPORTING','-fno-semantic-interposition','-DNDEBUG','-c',c,'-o',obj],out,None)
if __name__=='__main__':
 for n in sys.argv[1:]:
    objects={};make(n,objects)
    if n.endswith(('Bench','Probe','Frontier','Driver','Rate','Timing','Sample')):
        extra=[here/'timer.c'] if n.endswith(('Bench','Timing','Rate','Sample')) else []
        sp.run(['leanc','-O3','-o',out/n,*extra,*objects.values()],cwd=here,env=base.env,check=True)
    elif n.endswith('Plugin'):
        sp.run(['leanc','-shared','-o',out/(n+'.so'),*objects.values()],cwd=here,env=base.env,check=True)
