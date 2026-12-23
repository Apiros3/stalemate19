"""Cross-check the delivered sources, the archived input and the runtime accounting.
This is only a reproducibility check. No Lean theorem depends on this report.
"""
from pathlib import Path
import gzip,json,re,statistics
here=Path(__file__).resolve().parent
root=here.parent
if (root/'StalemateFast').is_dir():root=root/'StalemateFast'
d=here/'proofAll'
def records(f):return [json.loads(s) for s in (here/f).read_text().splitlines() if s.startswith('{')]
prior=records('fastCert.log')
full=records('allCert.log')
def read_file(f):return f.read_text()
def get(n):return read_file(d/(n+'.lean'))
def inputs(name):
    src=get(name)
    if name.startswith('Block'):
        rs=json.loads(re.search(r'^def input := (.+)$',src,re.M)[1]).splitlines()
        assert f'{len(rs)} input=true := by native_decide' in src
        log=(d/(name+'.log')).read_text()
        assert 'Lean.ofReduceBool' in log and 'sorryAx' not in log
        return rs
    x,y=re.findall(r'^import (\w+)$',src,re.M)
    assert 'def rows := '+x+'.rows ++ '+y+'.rows' in src
    return inputs(x)+inputs(y)
cpp=0
for (var,name),n in zip(re.findall(r'^def (odd|even) := (\w+)\.rows$',get('Replay'),re.M),[17,18],strict=True):
    rows=inputs(name)
    with gzip.open(root/f'StalemateVerification/Cpp/cases{n}.txt.gz','rt') as f:
        assert rows==[' '.join(x.split()) for x in f]
    meta=json.loads((here/f'inputs/full{n}.json').read_text())
    assert len(rows)==meta['rows']
    print('Window',n,'archive rows in order',len(rows),'distinct texts',len(set(rows)))
    cpp+=meta['cpp_us']/1e6
assert full[-1]['tasks']==len(full)-1==431
assert sorted(z['name'] for z in full[:-1])==sorted((d/'order.txt').read_text().splitlines())
saved={x['name']:x for x in prior[:-1]}
measure=[saved[z['name']] if z.get('resumed') else z for z in full[:-1]]
cpu=sum(z['cpu'] for z in measure)
peak=max(z['rss_KiB'] for z in measure)
print('Replay modules',len(measure),'from pilot',sum(bool(z.get('resumed')) for z in full[:-1]))
print('Pilot wall incl. 512 sampled even rows',prior[-1]['wall'],'s. Resumed run wall',full[-1]['wall'],'s.')
print('Distinct tasks CPU',round(cpu,3),'s. Maximum single-worker RSS',peak,'KiB.')
print('Historical C++ recorded',round(cpp,3),'s. CPU / historical recorded time',round(cpu/cpp,3))
for key in ['original','baseline','leaf']:
    print(key,'32-row median s',statistics.median(x['check_s'] for x in records('timing.jsonl') if x['trial']==key))
for fn in ['forestLarge.log','coverageArchive.log']:
    rec=records(fn)
    print(fn,'tasks',len(rec),'CPU s',round(sum(x['cpu'] for x in rec),3),'max worker KiB',max(x['rss_KiB'] for x in rec))
