"""Additional independent rows drawn within unrepresented portions of each band."""
from compare import *
import compare
out=b/'holdout'
compare.out=out
compare.exe=b/'fast'
compare.baseline=False
def independent():
 rng=random.Random(20261223)
 exclude=set()
 for name in ['control','second','sample']:
  for l in (b/'paired'/(name+'.txt')).read_text().splitlines():
   exclude.add(tuple(map(int,l.split()[:2])))
 bins=[]
 for n,j,population,sel in st.scheme():
  available=[x for x in population if x[:2] not in exclude]
  k=min(len(available),[40,40,40,40,40,36,15,10,6,3,1][j])
  if not k:continue
  test=rng.sample(available,k)
  bins.append((n,j,population,test))
 return bins
def make(pair):
 n,j,pop,sel=pair
 name='new%d-%02d'%(n,j)
 data=''.join(f"{n} {i} {s}\n" for n,i,c,s in sel)
 inp=out/(name+'.txt')
 inp.write_bytes(sp.check_output([src/'timed','tables'],input=data.encode()))
 bench(name)
if __name__=='__main__':
 out.mkdir(exist_ok=True)
 with cf.ThreadPoolExecutor(int(sys.argv[1])) as pool:list(pool.map(make,reversed(independent())))
