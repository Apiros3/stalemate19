"""Project CPU hours from measured per-assignment times. Python 3.10+. Run in sprint/."""
from pathlib import Path
import csv, collections

def read(file):
    with open(file) as f:return list(csv.DictReader(f))
def samples(folder, separate):
    by_id=collections.defaultdict(list)
    counts={}
    for file in sorted(Path(folder).glob("c*.csv")):
        for row in read(file):
            i=int(row['batch'])
            assert row['ok']=='true' and int(row['number'])==len(by_id[i])+1
            if separate: assert (row['prom']=='true')==(i>=19)
            assert counts.setdefault(i,int(row['count']))==int(row['count'])
            by_id[i].append(int(row['ns'])/3.6e12)
    return by_id,counts

def project(folder,separate,verbose=True):
    pop=read('strat/pop.csv')
    obs,counts=samples(folder, separate)
    setup={int(r['batch']):int(r['ns'])/3.6e12/int(r['vectors']) for p in Path('strat').glob('early*.csv') for r in read(p) if r['ok']=='true'}
    missing=[]
    work=[0.]*19;early=[0.]*19;maximum=[0.]*19;seeds=[0.]*19
    total=0

    for i,entry in enumerate(pop):
        N=int(entry['vectors']);P=int(entry['promo'])
        for j,n in [(i,N-P),(i+19,P)]:
            if n:
                if j not in setup:missing.append(j)
                else:early[i]+=setup[j]*n
        for j,n in ([(i,N-P),(i+19,P)] if separate else [(i,N)]):
            if not n:continue
            v=obs[j];total+=len(v)
            assert v or i==18 or (not separate and i==9), ('unexpected empty stratum',j)
            if not v:continue
            mass=n*counts[j]/min(2048 if separate else 1024,n)
            seeds[i]+=mass
            scale=mass/len(v)
            work[i]+=sum(v)*scale
            maximum[i]+=max(v)*scale
    if verbose:
        print('batch    M seeds     CPU hours    early hours   from largest per stratum')
        for i in range(19):print('%3d %11.2f %12.2f %13.2f %12.2f'%(i,seeds[i]/1e6,work[i],early[i],maximum[i]))
    if missing: raise ValueError(f"Missing early timings {missing}")
    print('%s, %d samples, %.1fM seeds, %.2f CPU h in search + %.2f CPU h enumeration = %.2f CPU h, %.2fh at 16 cores, %.2fh at 12 effective cores'%(folder,total,sum(seeds)/1e6,sum(work),sum(early),sum(work)+sum(early),(sum(work)+sum(early))/16,(sum(work)+sum(early))/12))
    return [w+e for w,e in zip(work,early)]
if __name__=='__main__':
    primary=project('strat/v4',True)
    holdout=project('v4',False,False)
