"""Recalculate the timing projections and audit the recorded sample sizes."""
from pathlib import Path
import json,os,subprocess,sys
from project import project,read
os.chdir(Path(__file__).resolve().parent)

def load(name):
    return json.loads(Path(name).read_text())
def bench():
    a=project('strat/v4',True)
    b=project('v4',False,False)
    print('\nComplete vectors, including all surviving assignments')
    pop=read('strat/pop.csv')
    assert read('hold/pop.csv')==pop
    c=list(a)
    times=[]
    for i,n in zip(range(2,7),[32,128,512,1024,1024]):
        data=read(f'pilot/{i}.csv')
        assert len(data)==n and all(int(r['batch'])==i and r['ok']=='true' for r in data)
        assert len({r['path'] for r in data})==n
        seconds=sum(int(r['ns']) for r in data)/1e9
        c[i]=seconds/n*int(pop[i]['vectors'])/3600
        times.append(load(f'pilot/SprintPilot{i}.json'))
        print(f'Batch {i}, n={n}, measured CPU seconds {seconds:.2f}, expanded CPU hours {c[i]:.2f}')
    print('Recorded Lean pilot samples',sum(t['rows'] for t in times),
          'CPU seconds for search / certificates',
          round(sum(t['search'] for t in times),2),round(sum(t['certificate_cpu'] for t in times),2))
    lines=Path('b18.log').read_text().splitlines()
    tasks=[json.loads(s) for s in lines if s.startswith('{"node"')]
    assert len(tasks)==59 and any('Split.good 18 [] = true' in l for l in lines)
    print('Batch 18 CPU seconds',round(sum(t['cpu'] for t in tasks),3),lines[-1])
    layout=Path('plan.log').read_text().split()
    packets=int(layout[0]);joins=int(layout[2])
    # Use an explicit time allowance, not a statistical upper bound.
    overhead=(10*packets+3*joins)/3600
    print(f'\nFull plan, {packets} packets, {joins} joins. Added CPU hours {overhead:.2f}')
    print('model           CPU h   CPU h + allowance    at 16 cores    at 12 effective cores')
    for mode,h in [('stratified',sum(a)),('unstratified',sum(b)),('complete 2-6',sum(c))]:
        print('%-14s %6.2f   %11.2f          %7.2f             %7.2f'%(mode,h,h+overhead,(h+overhead)/16,(h+overhead)/12))
    print('\nPrior sample replay',flush=True)
    subprocess.run([sys.executable,'paired/compare.py'],check=True)
if __name__=='__main__':bench()
