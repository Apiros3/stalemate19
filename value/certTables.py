"""Check both replay trees' static load fields, including promotion alternatives.
Run after scale/build.py and scale/certify.py have produced the proof tree.
The optional --prepare-only phase can run in parallel with the main proof tree.
Run --link-only after the replay has compiled to connect by definitional equality.
"""
import argparse, sys, os, subprocess as sp, time, re
from pathlib import Path
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--scale',type=Path,default=here.parent/'scale')
p.add_argument('--proof',type=Path)
p.add_argument('--out',type=Path,default=here/'loaderProof')
phase=p.add_mutually_exclusive_group()
phase.add_argument('--prepare-only',action='store_true')
phase.add_argument('--link-only',action='store_true')
phase.add_argument('--emit-bridge',action='store_true',help='emit ReplayTables.lean for context inspection')
args=p.parse_args()
scale=args.scale.resolve()
proof=(args.proof or scale/'proofAll').resolve()
out=args.out.resolve()
out.mkdir(exist_ok=True,parents=True)
sys.path.insert(0,str(scale))
import build
env=dict(build.env,LEAN_PATH=os.pathsep.join([str(out),str(proof),build.env['LEAN_PATH']]))
def run(cmd,wd=out,log=None):
    t=time.monotonic()
    r=sp.run(cmd,cwd=wd,env=env,capture_output=True,text=True)
    txt=r.stdout+r.stderr
    if log:(out/log).write_text(txt)
    print(cmd[0],log or cmd[-1],round(time.monotonic()-t,2),txt[:1500],flush=True)
    if r.returncode:r.check_returncode()
    if 'sorryAx' in txt:raise RuntimeError('unproved goal')
def compile(name,wd=out,flags=()):
    run(['lean','-s','131072','-j1','-DwarningAsError=true',*flags,'-o',out/(name+'.olean'),name+'.lean'],wd,name+'.log')
if not (args.link_only or args.emit_bridge):
    objs=[]
    for n in ['ProbeCheck','ProbeAll']:
        c=out/(n+'.c')
        obj=out/(n+'.o')
        compile(n,here,['-c',c])
        run(['leanc','-O3','-fPIC','-DLEAN_EXPORTING','-fno-semantic-interposition','-DNDEBUG','-c',c,'-o',obj])
        objs.append(obj)
    objs.extend(build.out/(n+'.o') for n in sorted(build.expand(['TicketQuick','ScanRates'])))
    so=out/'ProbeAll.so'
    run(['leanc','-shared',*objs,'-o',so])
    for n in (17,18):
        name='CheckLoad'+str(n)
        src=['import ProbeAll','open Chess Chess.Generator Chess.Generator.Scan Ticket BitSearch.Correct.Physical',
          'set_option maxRecDepth 10000','set_option maxHeartbeats 1000000']
        for leaf in sorted(proof.glob('Block'+str(n)+'L*.lean')):
            literal=re.search(r'^def input := (.+)$',leaf.read_text(),re.M).group(1)
            src.extend([f'namespace Copy{leaf.stem}',f'def rows := data {literal}',
                'theorem good : checkAll rows=true := by native_decide',f'end Copy{leaf.stem}'])
        src.append(f'#print axioms Copy{leaf.stem}.good')
        (out/(name+'.lean')).write_text('\n'.join(src)+'\n')
        compile(name,flags=['--plugin='+str(so)])
if not args.prepare_only:
    name='ReplayTables'
    src=['import Replay','import CheckLoad17','import CheckLoad18','open BitSearch.Correct.Physical',
      'set_option maxRecDepth 10000','set_option maxHeartbeats 1000000','namespace Replay']
    for node in (proof/'order.txt').read_text().splitlines():
        if node.startswith('Block'):
            rhs=f'Copy{node}.good'
        elif node.startswith('Branch'):
            l,r=re.findall(r'^import (\w+)$',(proof/(node+'.lean')).read_text(),re.M)
            rhs=f'check_append good{l} good{r}'
        elif node=='Replay':
            for lbl,node in re.findall(r'^def (odd|even) := (\w+)\.rows$',(proof/'Replay.lean').read_text(),re.M):
                src.extend([f'theorem {lbl}Tables : checkAll {lbl}=true := good{node}',
                   f'#print axioms {lbl}Tables'])
            continue
        else:raise ValueError(node)
        src.append(f'theorem good{node} : checkAll {node}.rows=true := {rhs}')
    if sum('Tables : checkAll' in line for line in src)!=2:raise RuntimeError('Unexpected replay format')
    src.append('end Replay')
    (out/(name+'.lean')).write_text('\n'.join(src)+'\n')
    if not args.emit_bridge:compile(name)
