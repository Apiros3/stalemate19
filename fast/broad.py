"""Broad differential regression. Include the complete 17-ply archive,
all 18-ply rows with <=10,000 completed visits, and both promotion tags."""
from compare import *
from tempfile import TemporaryDirectory
out=Path('broad')
out.mkdir(exist_ok=True)
def one(pair):
 k,rs=pair
 text=''.join(f"{n} {i} {r}\n" for n,i,c,r in rs)
 with TemporaryDirectory(dir=out) as tmp:
  inp=Path(tmp)/'input'
  with inp.open('wb') as f:sp.run([src/'timed','tables'], input=text.encode(),check=True,stdout=f)
  file=Path(tmp)/'log'
  stats=run('lean',b/'fast',inp,file)
  with gzip.open(out/f'{k:03d}.gz','wb') as f:f.write(file.read_bytes())
  print(k,len(rs),stats['calls'],stats['nodes'],round(stats['cpu'],3),flush=True)
def do():
 with gzip.open(src/'fresh.tsv.gz','rt') as f:
  next(f)
  rows=set()
  for l in f:
   n,i,_,_,nodes,_=map(int,l.split())
   if n==17 or nodes<=10000:rows.add((n,i))
 data=[x for x in st.records() if x[:2] in rows]
 data.sort(key=lambda x:-x[2])
 with cf.ThreadPoolExecutor(int(sys.argv[1])) as pool:
  list(pool.map(one,enumerate(data[j::110] for j in range(110))))
if __name__=='__main__':do()
