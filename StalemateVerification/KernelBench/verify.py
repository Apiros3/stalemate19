"""Build proof helpers and every selected certificate in dependency order.

Use LEAN_PATH pointing at the built modules in Lean/. No object files need
to be written into source directories. Set --out to retain build products.
"""
from pathlib import Path
import os,subprocess,tempfile,time,argparse
root=Path(__file__).resolve().parent
def check(out,helpers):
    out.mkdir(exist_ok=True,parents=True)
    env=dict(os.environ,LEAN_PATH=str(out)+os.pathsep+os.environ['LEAN_PATH'])
    src=[root/'NodeProof.lean',root/'KernelBundle.lean']
    manifest=root/'certificates/Samples.lean'
    if not helpers:
        src+=[manifest.with_name(l.split()[1]+'.lean') for l in manifest.read_text().splitlines() if l.startswith('import P')]
        src+=[manifest]
    for f in src:
        target=out/(f.stem+'.olean')
        t=time.monotonic()
        proc=subprocess.run(['lean','-j1','-s','65536','-DwarningAsError=true','-o',str(target),f.name],cwd=f.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(f.name,round(time.monotonic()-t,2),proc.stdout.strip(),flush=True)
        proc.check_returncode()
        if 'sorryAx' in proc.stdout:raise ValueError('Unexpected unproved declaration')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path)
    p.add_argument('--helpers',action='store_true')
    a=p.parse_args()
    if a.out:check(a.out.resolve(),a.helpers)
    else:
        with tempfile.TemporaryDirectory(dir=root) as tmp:check(Path(tmp),a.helpers)
