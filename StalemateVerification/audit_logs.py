"""Check internal consistency of the included replay reports and examples."""
from pathlib import Path
import gzip,re
base=Path(__file__).resolve().parent
logs=base/'Logs'
def indices(n):
 with gzip.open(base/'Audit'/f'pick{n}.gz','rt') as fh:return list(map(int,fh))
def summary():
 audit=(logs/'check.txt').read_text()
 assert 'sorryAx' not in audit
 assert 'All 225 Lean modules checked' in audit
 for name in ('minimum_of_checked','generated','solve_complete','MemoDFS.cpp_restart'):
  assert f"'Chess.Cpp.{name}' depends on axioms" in audit
 concrete=(base/'Audit'/'comparison.txt').read_text().splitlines()
 for i in (0,1,2,15,16,17):
  trial=(base/'Lean'/f'Trial{i}.lean').read_text()
  row=list(map(int,concrete[i].split()))
  assert f'row{i} : Array Int := #{row[1:24]}' in trial
  assert f'table{i} : Array Nat := #{row[25:409]}' in trial
  assert f'⟨{row[24]}, fun k s' in trial and row[-2]==0
  assert f"'Chess.Cpp.Trials.rejected{i}' depends on axioms: [propext]" in audit
 proposals=(base/'Audit/prices.txt').read_text().splitlines()
 for i,module in [(16,'PriceNegative'),(31,'PriceCompact')]:
  a=list(map(int,proposals[i].split()))
  source=(base/'Audit'/(module+'.lean')).read_text()
  assert f'input : Array Int := #{a[1:24]}' in source
  assert f'fromInput input ⟨{a[24]},values⟩' in source
  bits=re.findall(r'=> (0x[0-9a-f]+)',source)
  assert len(bits)==6
  assert [int(x,16)>>(3*j)&7 for x in bits for j in range(64)]==a[25:409]
  assert f'({a[409]}:Nat).testBit' in source
  death=int(re.search(r'deathBits : Nat := (0x[0-9a-f]+)',source)[1],16)
  assert [death>>(7*j)&127 for j in range(64)]==a[410:474]
  print('Matched numerical input and packed tables for',module)
 priceMap=[]; playMap=[]
 for n in (17,18):
  pick=indices(n)
  assert sorted(set(pick))==pick
  pick=set(pick)
  with gzip.open(base/'Cpp'/f'cases{n}.txt.gz','rt') as fh:
   for i,line in enumerate(fh,1):
    xs=list(map(int,line.split()))
    assert len(xs)==23
    alt=int(any(64<=x<128 for x in xs[8:16]))
    for extra in range(alt+1):priceMap.append((n,i,extra))
    if i in pick:
     pick.remove(i); playMap.append((n,i,alt))
  assert not pick
  print(n,'plies.',i,'archived rows and',sum(v[0]==n for v in playMap),'replayed.')
 def records(file):
  return sorted([list(map(int,x.split())) for x in (logs/file).read_text().splitlines() if re.match(r'^\d',x)])
 amounts=records('prices.txt')
 assert len(amounts)==(len(priceMap)+2499)//2500
 for i,row in enumerate(amounts):
  part=priceMap[i*2500:(i+1)*2500]
  assert row==[i,len(part),*part[0],*part[-1]]
 batches=records('batch.txt')
 assert len(batches)==(len(playMap)+2499)//2500
 for i,row in enumerate(batches):
  part=playMap[i*2500:(i+1)*2500]
  assert row[:3]==[i,len(part),len(part)+sum(x[2] for x in part)]
 print(len(priceMap),'numerical configurations.',sum(x[2] for x in batches),'searches.',sum(x[3] for x in batches),'nodes.')
if __name__=='__main__':summary()
