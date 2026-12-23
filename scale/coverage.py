"""Prove a generator range against the decoded archives in a replay tree.
An omitted --root requests all 19 batches. Supply --root BATCH [PATH...]
and --width N to subdivide one branch. The arity claim is checked in Lean.
The --empty switch proves the stronger statement that no rows are emitted.
"""
import argparse,concurrent.futures as cf, hashlib,json,os,time
from pathlib import Path
from build import here,env,out,root
from certify import run
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('proof',type=Path)
p.add_argument('directory',type=Path)
p.add_argument('--root',type=int,nargs='+')
p.add_argument('--width',type=int)
p.add_argument('--span',type=int,default=1)
p.add_argument('--jobs',type=int,default=1)
for flag in ['emit','empty','resume','rapid']:p.add_argument('--'+flag,action='store_true')
a=p.parse_args()
if min(a.span,a.jobs)<1:p.error('jobs and span must be positive')
if a.root and (min(a.root)<0 or not a.width or a.width<1):p.error('nonnegative path and positive width required')
if not a.root and a.width:p.error('there are 19 top-level batches')
d=a.directory.resolve();d.mkdir(exist_ok=True,parents=True)
proof=a.proof.resolve()
speed=here.parent/'rapid/out'
paths=[d,proof,root/'.extension']
plugin=out/'TicketQuick.so'
if a.rapid:
 plugin=speed/'RapidSegments.so'
 paths+= [speed,here.parent/'simulation/speed',here.parent/'plain',here.parent/'value',here.parent/'invariant']
settings=dict(env,LEAN_PATH=os.pathsep.join([*map(str,paths),env['LEAN_PATH']]))
if not a.emit and not (proof/'Replay.olean').exists():p.error('compile the replay tree first')
count=a.width if a.root else 19
target='Replay.odd Replay.even'
if a.root:
 batch,*path=a.root
 f=f'inside {target} {batch} {path}'
 result=f'part {target} {batch} {path}'
else:
 f=f'top {target}'
 result=f'cover {target}'
pre='''open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
'''
tasks=[]
def save(name,src):
 path=d/(name+'.lean')
 if not path.exists() or src!=path.read_text():path.write_text(src)
 tasks.append((name,src))
parts=[]
for i in range(0,count,a.span):
 k=min(count-i,a.span)
 name=f'CoverageRange{i:06d}'
 src='import Replay\nimport TicketLocal\n'+pre+f'namespace {name}\n'
 goal=f'rangeOK ({f}) {i} {k}=true'
 tactic='by native_decide'
 if a.rapid:
    src='import RapidCoverage\n'+src
    tactic='by\n  rw [←Rapid.'+('range_eq' if a.root else 'batch_eq')+']\n  native_decide'
 if a.empty:
    src+=f'''theorem localTest : {goal.replace(target,'[] []')} := {tactic}
theorem passed : {goal} := by
  have checked := localTest
  rw [rangeOK,List.all_eq_true] at checked ⊢
  exact fun j hj => emptyPart (checked j hj) _ _
'''
 else:src+=f'theorem passed : {goal} := {tactic}\n'
 src+=f'#print axioms passed\nend {name}\n'
 save(name,src)
 parts.append((i,k,name+'.passed'))
src=''.join('import '+n+'\n' for n,_ in tasks)+pre+'namespace Coverage\n'
while len(parts)>1:
 nxt=[]
 for j in range(0,len(parts)-1,2):
    i,b,left=parts[j];base,k,right=parts[j+1]
    assert base==i+b
    node=f'combined{i}_{b+k}'
    src+=f'''theorem {node} : rangeOK ({f}) {i} {b+k}=true :=
  rangeJoin (f:={f}) (base:={i}) (i:={b}) (j:={k}) {left} {right}
'''
    nxt.append((i,b+k,node))
 if len(parts)%2:nxt.append(parts[-1])
 parts=nxt
top=parts[0][2]
if a.root:
 src+=f'''theorem arity : width {batch} {path}=some {count} := by native_decide
theorem checked : {result}=true := combine (n:={count}) arity {top}
'''
else:
 src+=f'theorem checked : {result}=true := all_parts {top}\n'
src+='#check checked\n#print axioms checked\nend Coverage\n'
save('Coverage',src)
if a.emit:raise SystemExit(0)
key=hashlib.sha256((out/'source.sha256').read_bytes()+(here/'TicketLocal.lean').read_bytes())
key.update(plugin.read_bytes())
for n in (proof/'order.txt').read_text().splitlines():key.update((proof/(n+'.lean')).read_bytes())
for n,s in tasks:key.update(s.encode())
def compile(t):
 name,src=t
 obj=d/(name+'.olean');stamp=d/(name+'.stamp');log=d/(name+'.log')
 if a.resume and obj.exists() and stamp.exists() and stamp.read_text()==key.hexdigest():return dict(node=name,resumed=True)
 stamp.unlink(missing_ok=True)
 ret=run(['lean','-s','131072','-j1','-DwarningAsError=true','--plugin='+str(plugin),'-o',obj,name+'.lean'],d,log,settings)
 assert 'sorryAx' not in log.read_text()
 stamp.write_text(key.hexdigest())
 return dict(node=name,**ret)
start=time.monotonic()
with cf.ThreadPoolExecutor(a.jobs) as pool:
 for r in cf.as_completed([pool.submit(compile,t) for t in tasks[:-1]]):
    print(json.dumps(r.result()),flush=True)
print(json.dumps(compile(tasks[-1])))
print((d/'Coverage.log').read_text())
print('Elapsed seconds',round(time.monotonic()-start,3))
