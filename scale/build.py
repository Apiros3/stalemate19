"""Compile the actual Lean definitions. Run the regular proof builds first."""
from pathlib import Path
import concurrent.futures as cf, os,re,subprocess as sp,sys,time,hashlib
here=Path(__file__).resolve().parent
root=here.parent
if (root/'StalemateFast').is_dir():root=root/'StalemateFast'
core=root/'StalemateVerification'
out=here/'out'
out.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,root/'.formal',root/'.checked',core/'.build'])),TMPDIR=str(out))
assert (root/'.formal/ScanBridge.olean').exists()
paths=[core/'Lean',core/'Generation',root/'fast',root/'memokey',root/'equiv',here]
paths.extend(root/'Formal'/d for d in ['Generator','Capture','Match','Setup','Bitboard'])
mods={x.stem:x for p in paths for x in p.glob('*.lean')}
mods.update({x.stem:x for x in (core/'Benchmark').glob('Bit*.lean')})
def deps(n):
 return set(re.findall(r'^import (\w+)',mods[n].read_text(),re.M))&mods.keys()
def expand(names):
 s=set(names);q=list(s)
 while q:
  n=q.pop()
  for m in deps(n)-s:q.append(m);s.add(m)
 return s
def cmd(a,wd=out):
 p=sp.run(a,cwd=wd,env=env,text=True,capture_output=True)
 if p.returncode:print(p.stdout+p.stderr,flush=True);p.check_returncode()
 return p.stdout+p.stderr
def build(n):
 src=mods[n];c=out/(n+'.c');o=out/(n+'.o');log=out/(n+'.log')
 t=time.monotonic()
 if (o.exists() and o.stat().st_mtime>src.stat().st_mtime and os.getenv('REBUILD')!='1' and
     (src.parent!=here or ((out/(n+'.olean')).exists() and
      all((out/(m+'.o')).stat().st_mtime<=o.stat().st_mtime for m in deps(n))))):return
 args=['lean','-j1','-s','262144','-DwarningAsError=true','-c',c]
 if src.parent==here:args+=['-o',out/(n+'.olean')]
 msg=cmd(args+[src.name],src.parent);log.write_text(msg)
 assert 'sorryAx' not in msg
 cmd(['leanc','-O3','-fPIC','-DLEAN_EXPORTING','-fno-semantic-interposition','-DNDEBUG','-c',c,'-o',o])
 print(n,round(time.monotonic()-t,2),flush=True)
def main():
 jobs=int(sys.argv[1]);names=sys.argv[2:] or ['TicketMain']
 todo=expand(names)
 print('Total',len(todo),flush=True)
 orig={n for n in todo if mods[n].parent!=here}
 large=['OpeningCost','Screen','OpeningFirst','Loyd','BlackOpening','Trial2','LayoutStart','CppDistance','Opening','GuardOpening','FlipOpening']
 with cf.ThreadPoolExecutor(jobs) as w:
  list(w.map(build,sorted(orig-set(large))))
 for n in large:
  if n in orig: build(n)
 todo-=orig
 while todo:
  avail={n for n in todo if not deps(n)&todo}
  assert avail
  for n in sorted(avail):build(n)
  todo-=avail
 if 'TicketMain' in names:
  objects=[n+'.o' for n in sorted(expand(['TicketMain']))]
  cmd(['leanc','-O3','-o','ticket',*objects])
  print('Built ticket')
  plugin=[n+'.o' for n in sorted(expand(['TicketQuick']))]
  cmd(['leanc','-shared','-o','TicketQuick.so',*plugin])
  print('Built native Lean modules for --plugin')
  files=[mods[n] for n in sorted(expand(['TicketMain']))]
  (out/'source.sha256').write_text(''.join(hashlib.sha256(x.read_bytes()).hexdigest()+'  '+x.name+'\n' for x in files))
if __name__=='__main__':main()
