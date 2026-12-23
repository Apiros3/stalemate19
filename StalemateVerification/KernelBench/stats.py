"""Read timing logs and compare compatible inputs across variants."""
from pathlib import Path
import json
root=Path(__file__).resolve().parent
tests={}
for name in ('controls','measurements','fused','packed','splitrun','indexed'):
    path=root/name/'times.jsonl'
    if not path.is_file():continue
    records=list(map(json.loads,path.read_text().splitlines()))
    for r in records:
        i=(r['plies'],r['row'],r['cpp_nodes'])
        ts=tests.setdefault(i,{})
        ts['baseline' if name in ('controls','measurements') else name]=r
names=('baseline','fused','packed','splitrun','indexed')
print('plies row C++nodes',*names)
for k,val in sorted(tests.items(),key=lambda kv:(kv[0][2],kv[0][0])):
    cells=[]
    for name in names:
        v=val.get(name)
        if not v:cells.append('-')
        elif v['status']=='pass':cells.append(f"{v['cpu_s']:.3f}s/{v['peak_KiB']/1024:.0f}MiB")
        else:cells.append(v['status'])
    print(*k,*cells)
for name in names:
    wins=[(k,v[name]) for k,v in tests.items() if name in v and v[name]['status']=='pass']
    print(name,'passed',len(wins),'sum CPU s',round(sum(t['cpu_s'] for _,t in wins),3),'sum nodes',sum(k[2] for k,v in wins))
comparable=[v for (n,i,c),v in tests.items() if c>0 and all(v.get(k,{}).get('status')=='pass' for k in ('baseline','packed'))]
if comparable:
    a,b=[sum(v[k]['cpu_s'] for v in comparable) for k in ('baseline','packed')]
    print(f'Paired nonzero controls {len(comparable)}, baseline {a:.3f} CPU s, fused packed {b:.3f} CPU s, ratio {a/b:.2f}')
timed=[v['splitrun'] for v in tests.values() if v.get('splitrun',{}).get('status')=='pass']
if timed:
    t=sum(r['cpu_s'] for r in timed)
    visits=sum(r['cpp_nodes'] for r in timed)
    if visits:
        print(f'Split CPU seconds per visit {t/visits:.4f}. Hypothetical core-years at that rate for 15,275,800,915 visits {t/visits*15275800915/31557600:.1f}. See README for limitations.')
