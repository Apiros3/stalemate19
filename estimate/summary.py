"""Reproduce estimates from the two samples. Run inside this directory."""
from pathlib import Path
from statistics import mean
import csv
here=Path(__file__).resolve().parent
def read(p):
    with p.open() as f:return list(csv.DictReader(f))
pop=read(here/'pop.csv' if (here/'pop.csv').exists() else here/'repeat/pop.csv')
early=read(here/'report4.csv' if (here/'report4.csv').exists() else here.parent/'simulation/speed/report4.csv')
x=[{} for _ in range(19)]
data=[{} for _ in range(19)]
for pattern,mode in [('c[0-9]*.csv',0),('new[0-9]*.csv',1),('repeat/b[0-9]*.csv',2)]:
    for file in sorted(here.glob(pattern)):
        for row in read(file):
            i=int(row['batch'])
            if mode==0 and i==11:continue # The old test stopped on a gap. Use the complete rerun for this batch.
            assert row['ok']=='true'
            j=int(mode==2)
            k=int(row['count'])
            assert x[i].setdefault(j,k)==k
            data[i].setdefault(j,[]).append(float(row['ns'])/1e9)
fees=[0.0,0.0]
nobs=[0,0]
setup=0.0
print("Batch | First sample | Independent substitution | Days 1 | Days 2")
for i,item in enumerate(pop):
    n=int(item['vectors'])
    setup+=int(early[i]['ns'])*1e-9*n/256
    days=[]
    for series in [0,1]:
        j=1 if series==1 and i in range(1,7) else 0
        ns=256 if j==0 else 512
        values=data[i].get(j,[])
        if j==series:nobs[j]+=len(values)
        if i!=18:
            assert values
            d=n*x[i][j]/ns*mean(values)/86400
        else:d=0.0
        fees[series]+=d
        days.append(d)
    print('%5d %14d %25d %9.2f %8.2f'%(i,len(data[i].get(0,[])),len(data[i].get(1,[])),*days))
print('Timed assignments',nobs,'total',sum(nobs))
print('Early stage core-hours (rough, using elapsed times):',round(setup/3600,2))
print('Projected core-days including early stage:',[round(x+setup/86400,2) for x in fees])
