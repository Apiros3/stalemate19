"""Transfer verified results to the reference search and expose the coverage obligation."""
import argparse,os,re,sys
from pathlib import Path
from build import here,root,env
from certify import run
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--proof',type=Path,default=here/'proofAll')
p.add_argument('--loader',type=Path,default=here.parent/'value/loaderProof')
args=p.parse_args()
proof=args.proof.resolve()
d=args.loader.resolve()
required=[d/'ReplayTables.olean',proof/'Replay.olean']
for f in required:
 if not f.is_file():sys.exit(f'Missing {f}')
source=(proof/'Replay.lean').read_text()
tree=dict(re.findall(r'^def (odd|even) := (\w+)\.rows$',source,re.M))
def number(k):
 return int(re.search(r'rows.length=(\d+)',(proof/(tree[k]+'.lean')).read_text()).group(1))
steps=['import ReplayTables','import TicketTransfer','open Chess Chess.Generator Chess.Generator.Scan Ticket',
       'set_option maxRecDepth 50000','set_option maxHeartbeats 2500000','namespace Replay']
for side,n,eq in [('odd',17,'inl'),('even',18,'inr')]:
 steps.append(f'''theorem {side}Count : {side}.length={number(side)} := {tree[side]}.count
theorem {side}Reference : Pass .reference {n} {side} :=
  reference_archive (.{eq} rfl) grid {side}Tables {tree[side]}.valid
theorem {side}Restart : ∀ x ∈ {side}, ∀ hash : Chess.Cpp.Node → Nat,
    (BitSearch.Fast.fastRestart load x {n}).found =
    (Chess.Cpp.Indexed.restart Propose.pot hash 15 1500000 x {n}).found :=
  fun _ mem => restart_decision (.{eq} rfl) grid
    (BitSearch.Correct.Physical.each_checked {side}Tables mem)
#check {side}Count
#check {side}Reference
#print axioms {side}Reference
#print axioms {side}Restart''')
steps.append('''theorem referenceCertificate (complete : cover odd even=true) : certificate=true :=
  original_certificate grid oddTables evenTables combined complete
theorem minimum_if_covered (complete : cover odd even=true) : LeastStalemate 19 :=
  Ticket.minimum oddReference evenReference complete
theorem minimum_via_fast (complete : cover odd even=true) : LeastStalemate 19 :=
  Ticket.finish oddTables evenTables combined complete
#check minimum_if_covered
#print axioms referenceCertificate
#print axioms minimum_if_covered
#print axioms minimum_via_fast
end Replay''')
(d/'ArchiveResult.lean').write_text('\n'.join(steps)+'\n')
paths=[d,proof,root/'.extension']
if here.parent!=root:
 paths.extend(here.parent/f for f in ['bridge','step','value','simulation','invariant'])
settings=dict(env,LEAN_PATH=os.pathsep.join([*map(str,paths),env['LEAN_PATH']]))
log=d/'ArchiveResult.log'
print(run(['lean','-s','131072','-j1','-DwarningAsError=true','-o','ArchiveResult.olean','ArchiveResult.lean'],d,log,settings))
assert 'sorryAx' not in log.read_text()
print(log.read_text())
