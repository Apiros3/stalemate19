"""Build the coverage checker and native plugin on top of scale/build.py."""
from pathlib import Path
import sys,os,re,subprocess as sp,time
here=Path(__file__).resolve().parent
root=here.parent
sys.path.insert(0,str(root/'scale'))
import build
out=here/'out';out.mkdir(exist_ok=True)
paths=[out,root/'.extension',here,root/'value',root/'plain',root/'simulation/speed']
env=dict(build.env,LEAN_PATH=os.pathsep.join([*map(str,paths),build.env['LEAN_PATH']]),TMPDIR=str(out))
allfiles={x.stem:x for d in paths[2:] for x in d.glob('*.lean')}
allfiles.update(build.mods)
def deps(n):
 return sorted(set(re.findall(r'^import (\w+)',allfiles[n].read_text(),re.M)))
def run(args,wd,log):
 start=time.monotonic()
 r=sp.run(args,cwd=wd,env=env,capture_output=True,text=True)
 s=r.stdout+r.stderr
 if log:log.write_text(s)
 if r.returncode or 'sorryAx' in s:raise RuntimeError(s[:2200])
 return time.monotonic()-start
def make(n,seen):
 if n in seen:return
 if n in build.mods and (build.out/(n+'.o')).exists():
    for m in build.expand([n]):seen[m]=build.out/(m+'.o')
    return
 f=allfiles[n]
 for m in deps(n):make(m,seen)
 obj=out/(n+'.o');seen[n]=obj
 if obj.exists() and (out/(n+'.olean')).exists() and obj.stat().st_mtime>max([f.stat().st_mtime]+[seen[m].stat().st_mtime for m in deps(n)]):return
 c=out/(n+'.c')
 t=run(['lean','-s','262144','-j1','-DwarningAsError=true','-o',out/(n+'.olean'),'-c',c,f.name],f.parent,out/(n+'.log'))
 t+=run(['leanc','-fPIC','-O3','-DLEAN_EXPORTING','-fno-semantic-interposition','-DNDEBUG','-c',c,'-o',obj],out,None)
 print(n,round(t,2),flush=True)
def main():
 targets=sys.argv[1:] or ['RapidMain']
 seen={}
 for target in targets:
    make(target,seen)
 if 'RapidMain' in targets:
    obj=[p for _,p in sorted(seen.items())]
    run(['leanc','-O3','-o','rapid',*obj],out,None)
    run(['leanc','-shared','-o','RapidSegments.so',*[p for p in obj if p.stem!='RapidMain']],out,None)
    print('Compiled',len(obj),'native modules')
if __name__=='__main__':main()
