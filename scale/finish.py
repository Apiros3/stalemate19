"""After finalize.py, consume a complete coverage certificate.
A subtree proof has a different type and is rejected by Lean.
"""
from pathlib import Path
import argparse,os
from build import root,here,env
from certify import run
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('directory',type=Path)
p.add_argument('--proof',type=Path,default=here/'proofAll')
p.add_argument('--loader',type=Path,default=here.parent/'value/loaderProof')
p.add_argument('--module',choices=['Forest','Coverage'],default='Forest')
a=p.parse_args()
d=a.directory.resolve()
paths=[d,a.loader.resolve(),a.proof.resolve(),root/'.extension',here.parent/'rapid/out']
if root!=here.parent:
    paths.extend(here.parent/f for f in ['bridge','step','simulation','invariant','simulation/speed','value','plain'])
for folder,n in [(d,a.module),(paths[1],'ArchiveResult'),(paths[2],'Replay')]:
    if not (folder/(n+'.olean')).is_file():p.error('please compile '+n)
# Give an actionable diagnostic before Lean tries to unfold different large predicates.
# The type of the proof term below independently enforces full coverage.
if 'theorem checked : part ' in (d/(a.module+'.lean')).read_text():
    p.error('the selected proof covers only one subtree. Full coverage of all 19 batches is required')
settings=dict(env,LEAN_PATH=os.pathsep.join([*map(str,paths),env['LEAN_PATH']]))
src=f'''import ArchiveResult
import {a.module}
namespace Replay
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
theorem minimum : Chess.LeastStalemate 19 := minimum_if_covered {a.module}.checked
#check minimum
#print axioms minimum
end Replay
'''
(d/'Minimum.lean').write_text(src)
obj=d/'Minimum.olean'
obj.unlink(missing_ok=True)
log=d/'Minimum.log'
print(run(['lean','-s','131072','-j1','-DwarningAsError=true','-o',obj,'Minimum.lean'],d,log,settings))
if 'sorryAx' in log.read_text():raise ValueError('unproved goal')
print(log.read_text())
