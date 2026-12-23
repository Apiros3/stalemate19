from pathlib import Path
import gzip
here=Path(__file__).resolve().parent
cpp=here.parent/'Cpp'
def records():
 for n in [17,18]:
  rows=gzip.open(cpp/f'cases{n}.txt.gz','rt')
  counts=gzip.open(here/f'nodes{n}.txt.gz','rt')
  for i,(r,c) in enumerate(zip(rows,counts,strict=True),1):
   yield n,i,int(c),r.strip()
