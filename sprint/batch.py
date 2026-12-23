from pathlib import Path
import subprocess as sp,sys,concurrent.futures as cf
def job(task):
 d,src,n,batches=task
 d=Path(d);d.mkdir(exist_ok=True)
 print(d,batches,flush=True)
 with open(d/('c'+str(batches[0])+'.csv'),'w') as out,open(d/('c'+str(batches[0])+'.log'),'w') as err:
    sp.run(['out/SprintTiming',str(n),src,*map(str,batches)],stdout=out,stderr=err,check=True)
if __name__=='__main__':
 d,src,n,workers=sys.argv[1:5]
 groups=[[0],[1],[2,10],[3,11],[4,12,13],[5,14,15],[6,7,8,9,16,17,18]]
 if 'strat' in src:groups.extend([[24,25,26],[27,28,33,34,35,36,37]])
 with cf.ThreadPoolExecutor(max_workers=int(workers)) as e:list(e.map(job,[(d,src,n,b) for b in groups]))
