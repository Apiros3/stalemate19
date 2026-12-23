"""Create a bundle of one successful kernel proof per archive row."""
import json
from pathlib import Path
root=Path(__file__).resolve().parent
samples={}
for folder in ('controls','measurements','fused','splitrun','packed'):
    path=root/folder/'times.jsonl'
    if not path.is_file():continue
    for r in map(json.loads,path.read_text().splitlines()):
        if r['status']!='pass': continue
        key=r['plies'],r['row']
        samples[key]=folder,r['cpp_nodes']
bundle=root/'certificates'
bundle.mkdir(exist_ok=True)
proof=[]
for n in (17,18):
    entries=[]
    for (k,i),(folder,count) in sorted(samples.items(),key=lambda t:t[1][1]):
        if k!=n:continue
        ns=f'P{n}R{i}'
        source=(root/folder/f'{ns}.lean').read_text()
        (bundle/f'{ns}.lean').write_text(source)
        proof.append('import '+ns)
        verdict=ns+'.rejected'
        if folder=='splitrun':verdict='(bad_of_count '+verdict+')'
        entries.append('  ⟨'+ns+'.row,'+ns+'.proposal,by decide +kernel,'+verdict+'⟩')
    (bundle/f'batch{n}.tmp').write_text(f'''
def sample{n} : List (Entry {n}) := [
'''+',\n'.join(entries)+f''']

theorem complete{n} (hash : Node → Nat) :
    negative {n} (sample{n}.map Entry.row) (prices sample{n}) hash=true :=
  checked sample{n} hash
#print axioms complete{n}
''')
proof+=['import KernelBundle','namespace Chess.Cpp.KernelBench','set_option maxHeartbeats 10000000']
for n in (17,18):
 p=bundle/f'batch{n}.tmp'
 proof.append(p.read_text())
 p.unlink()
proof.append('end Chess.Cpp.KernelBench')
(bundle/'Samples.lean').write_text('\n'.join(proof)+'\n')
print(len(samples),'certified rows')
