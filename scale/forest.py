"""Split arbitrary slow child ranges and check the entire partition.
Use --root with a plan to run a subtree. Without --root, prove coverage of
all 19 batches. Each plan line is a batch, zero or more child indices, and
the claimed width. Each non-root split needs a split parent. Lean rechecks
every width, every interval, every branch and the assembly of all parts.
"""
from pathlib import Path
import os,hashlib,argparse,time,json,concurrent.futures as cf
from build import root,here,out,env
from certify import run
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('proof',type=Path)
p.add_argument('directory',type=Path)
p.add_argument('--plan',type=Path)
p.add_argument('--root',type=int,nargs='+',default=[])
p.add_argument('--shard',type=int,nargs=2,metavar=('INDEX','TOTAL'))
p.add_argument('--jobs',type=int,default=1)
p.add_argument('--span',type=int,default=1)
for flag in ['empty','emit','resume','join-only']:
    p.add_argument('--'+flag,action='store_true')
a=p.parse_args()
if a.shard and not 0<=a.shard[0]<a.shard[1]:p.error('shard index must be in [0,total)')
if a.shard and a.join_only:p.error('join-only needs outputs from all shards')
if min(a.jobs,a.span)<1:p.error('jobs and span must be positive')
proof=a.proof.resolve()
dest=a.directory.resolve()
dest.mkdir(exist_ok=True,parents=True)
speed=here.parent/'rapid/out'
plugin=speed/'RapidSegments.so'
paths=[dest,proof,root/'.extension',speed,here.parent/'simulation/speed',here.parent/'plain',here.parent/'value',here.parent/'invariant']
settings=dict(env,LEAN_PATH=os.pathsep.join([*map(str,paths),env['LEAN_PATH']]))
if not a.emit and not a.empty and not (proof/'Replay.olean').exists():p.error('compile the replay tree first')
start=tuple(a.root)
widths={} if start else {():19}
if a.plan:
    for raw in a.plan.read_text().splitlines():
        fields=raw.split('#')[0].split()
        if not fields:continue
        *trail,w=map(int,fields)
        q=tuple(trail)
        if not q or min(*trail,w)<0 or q in widths:p.error('bad plan entry '+raw)
        widths[q]=w
if start not in widths:p.error('a selected root needs an entry in the plan')
for q in widths:
    if q!=start and (q[:len(start)]!=start or q[-1]>=widths.get(q[:-1],0)):
        p.error('missing split parent or out of range '+str(q))
head='''open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
'''
target='[] []' if a.empty else 'Replay.odd Replay.even'
replay='' if a.empty else 'import Replay\n'
tasks={}
leaves=[]
levels={}
def emit(name,text,deps=()):
    if name in tasks:raise ValueError(name)
    tasks[name]=(text,deps)
    file=dest/(name+'.lean')
    if a.shard:
        if not file.is_file() or file.read_text()!=text:p.error('use --emit to prepare the workspace before running shards')
    elif not file.is_file() or file.read_text()!=text:file.write_text(text)
def generate(q):
    suffix=''.join('_'+str(i) for i in q)
    key='ForestNode'+suffix if q!=start else 'Forest'
    if q:
        b,*path=q
        f=f'inside {target} {b} {path}'
        result=f'part {target} {b} {path}'
    else:
        f=f'top {target}'
        result=f'cover {target}'
    def goal(i,k):return f'rangeOK ({f}) {i} {k}=true'
    w=widths[q]
    pieces=[]
    imports=[]
    body=''
    i=0
    while i<w:
        if q+(i,) in widths:
            name=generate(q+(i,))
            label='child'+str(i)
            body+=f'''theorem {label} : {goal(i,1)} := by
  apply single
  exact {name}.checked
'''
            k=1
        else:
            k=1
            while k<a.span and i+k<w and q+(i+k,) not in widths:k+=1
            name=f'ForestLeaf{suffix}R{i}C{k}'
            tactic='by\n  rw [←Rapid.'+('range_eq' if q else 'batch_eq')+']\n  native_decide'
            src=replay+'import RapidCoverage\nimport TicketLocal\n'+head+f'namespace {name}\n'
            src+=f'theorem checked : {goal(i,k)} := {tactic}\n'
            emit(name,src+f'#print axioms checked\nend {name}\n')
            leaves.append(name)
            label=name+'.checked'
        imports.append(name)
        pieces.append((i,k,label))
        i+=k
    while len(pieces)>1:
        nxt=[]
        for j in range(0,len(pieces)-1,2):
            i,k,left=pieces[j]
            s,t,right=pieces[j+1]
            assert s==i+k
            label=f'join{i}_{k+t}'
            body+=f'''theorem {label} : {goal(i,k+t)} :=
  rangeJoin (f:={f}) (base:={i}) (i:={k}) (j:={t}) {left} {right}
'''
            nxt.append((i,k+t,label))
        if len(pieces)%2:nxt.append(pieces[-1])
        pieces=nxt
    full=pieces[0][2] if pieces else '(by rfl)'
    src=replay+'import TicketLocal\n'+''.join('import '+m+'\n' for m in imports)+head+f'namespace {key}\n'
    if 'apply single' in body:
        src+='''private theorem single {f : Nat → Bool} {i : Nat} (h : f i=true) :
    rangeOK f i 1=true := by
  change (f i && true)=true
  rw [h]
  rfl
'''
    src+=body
    if q:
        src+=f'''theorem arity : width {b} {path}=some {w} := by native_decide
theorem checked : {result} := combine (n:={w}) arity {full}
'''
    else:src+=f'theorem checked : {result} := all_parts {full}\n'
    if a.empty and q:
        src+=f"theorem anyArchive (a b : List Raw) : part a b {b} {path}=true := emptyPart checked _ _\n"
    emit(key,src+f'#check checked\n#print axioms checked\nend {key}\n',imports)
    levels.setdefault(len(q),[]).append(key)
    return key
generate(start)
print('Leaves',len(leaves),'joins',len(widths),flush=True)
if a.emit:raise SystemExit(0)
digest=hashlib.sha256((out/'source.sha256').read_bytes()+(here/'TicketLocal.lean').read_bytes())
digest.update(plugin.read_bytes())
if not a.empty:
    for n in (proof/'order.txt').read_text().splitlines():digest.update((proof/(n+'.lean')).read_bytes())
keys={}
for n,(src,deps) in tasks.items():
    h=digest.copy()
    h.update(src.encode())
    for dep in deps:h.update(keys[dep].encode())
    keys[n]=h.hexdigest()
def check(n,required=False):
    obj=dest/(n+'.olean')
    stamp=dest/(n+'.stamp')
    if (required or a.resume) and obj.exists() and stamp.exists() and stamp.read_text()==keys[n]:
        return dict(node=n,resumed=True)
    if required:raise ValueError('missing or stale shard '+n)
    stamp.unlink(missing_ok=True)
    log=dest/(n+'.log')
    ret=run(['lean','-s','131072','-j1','-DwarningAsError=true','--plugin='+str(plugin),'-o',obj,n+'.lean'],dest,log,settings)
    if 'sorryAx' in log.read_text():raise ValueError(n)
    stamp.write_text(keys[n])
    return dict(node=n,**ret)
t=time.monotonic()
with cf.ThreadPoolExecutor(a.jobs) as pool:
    def launch(names,required=False):
        for f in cf.as_completed([pool.submit(check,n,required) for n in names]):
            print(json.dumps(f.result()),flush=True)
    if a.shard:
        i,n=a.shard
        launch(leaves[i::n])
    else:
        launch(leaves,a.join_only)
        for depth in sorted(levels,reverse=True):launch(levels[depth])
        print((dest/'Forest.log').read_text())
print('Elapsed seconds',round(time.monotonic()-t,3))
