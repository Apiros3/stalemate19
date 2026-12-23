"""Strictly check the current formalization in a fresh directory.
Run after StalemateVerification/check.py --keep and check_new.py and check_formal.py."""
from pathlib import Path
import os, re, sys, subprocess as sp, concurrent.futures as pool
from collections import Counter
root=Path(__file__).resolve().parent
base=root/'StalemateVerification/.build'
ext=root/'.checked'
formal=root/'.formal'
dest=root/'.extension'
dirs=['invariant','simulation','step','value','scale','bridge','plain','rapid']
assert (formal/'ScanBridge.olean').exists()
assert (base/'Verification.olean').exists() and (ext/'Interface.olean').exists()
dest.mkdir(exist_ok=True)
if '--resume' not in sys.argv:
    for old in dest.glob('*.olean'):
        old.unlink()
files=[s for d in dirs for s in (root/d).glob('*.lean')]
mods={s.stem:s for s in files}
assert len(files)==len(mods)
dep={n:set(re.findall(r'^import (\w+)',s.read_text(),re.M)) & mods.keys() for n,s in mods.items()}
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,formal,ext,base])),TMPDIR=str(dest))
def compile_one(n):
    f=mods[n]
    obj=dest/(n+'.olean')
    if '--resume' in sys.argv and obj.is_file() and obj.stat().st_mtime>max([f.stat().st_mtime]+[(dest/(m+'.olean')).stat().st_mtime for m in dep[n]]):
        print('Up to date',n,flush=True)
        return
    if re.search(r'\b(sorry|admit|axiom|native_decide|bv_decide|ofReduceBool|extern|implemented_by)\b',f.read_text()):
        raise ValueError(f'Unexpected declaration or tactic in {n}')
    r=sp.run(['lean','-s','131072','-j1','-DwarningAsError=true','-o',dest/(n+'.olean'),f.name],
             cwd=f.parent,capture_output=True,text=True,env=env)
    print(('FAILED ' if r.returncode else 'Checked ')+n+'\n'+r.stdout+r.stderr,flush=True)
    r.check_returncode()
    assert 'sorryAx' not in r.stdout and 'ofReduceBool' not in r.stdout
jobs=int(sys.argv[1]) if len(sys.argv)>1 else 3
done=set()
todo=set(mods)
live={}
with pool.ThreadPoolExecutor(jobs) as p:
    while todo or live:
        for n in sorted([n for n in todo if dep[n]<=done])[:jobs-len(live)]:
            todo.remove(n)
            live[p.submit(compile_one,n)]=n
        if not live: raise RuntimeError(todo)
        for f in pool.wait(live,return_when=pool.FIRST_COMPLETED).done:
            f.result()
            done.add(live.pop(f))
print('Strict checks passed:',len(done),'modules.',dict(Counter(x.parent.name for x in files)))
