"""Recompute comparisons and the three coverage projections from the recorded CPU clocks."""
from pathlib import Path
import contextlib,io,os,sys,json
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base))
from project import project,read

def projection(verbose=True):
    os.chdir(base)
    sizes={2:32,3:128,4:512,5:1024,6:1024}
    with contextlib.nullcontext() if verbose else contextlib.redirect_stdout(io.StringIO()):
        a=project('rush/warm_strat',True,False)
        b=project('rush/warm_hold',False,False)
    c=list(a)
    population=read('strat/pop.csv')
    old=new=0
    count=0
    for i,n in sizes.items():
        before=read(f'pilot/{i}.csv')
        after=read(f'rush/pilot/{i}.csv')
        assert len(before)==len(after)==n
        assert all(x['path']==y['path'] and x['ok']==y['ok']=='true' and x['batch']==y['batch']==str(i) for x,y in zip(before,after))
        o=sum(int(row['ns']) for row in before)/1e9
        t=sum(int(row['ns']) for row in after)/1e9
        old+=o;new+=t;count+=n
        c[i]=t*int(population[i]['vectors'])/(n*3600)
        if verbose: print(f'Whole vectors in batch {i}   n={n:4d}   {o:.2f} -> {t:.2f} CPU s   {o/t:.2f}x')
    if verbose:
        print(f'All {count} full vectors    {old:.2f} -> {new:.2f} CPU s   {old/new:.2f}x')
        for ver,folder in [('Sprint','pilot'),('Rush','rush/pilot')]:
            checks=[json.loads((Path(folder)/f'{ver}Pilot{i}.json').read_text()) for i in sizes]
            assert all(f'{ver}Pilot{j}.checked' in (Path(folder)/f'{ver}Pilot{j}.log').read_text() for j in sizes)
            print(ver,'native proof pilot',sum(r['rows'] for r in checks),'vectors, %.2f CPU seconds'%sum(r['certificate_cpu'] for r in checks))
    plan=Path('rush/layout.log').read_text().split()
    packets,joins=int(plan[0]),int(plan[2])
    # These startup and join allowances are engineering estimates.
    overhead=(10*packets+3*joins)/3600
    hours=[sum(z)+overhead for z in (a,b,c)]
    if verbose:
        print(f'{packets} packets, {joins} joins, {overhead:.2f} CPU h allowance')
        print('model               CPU h       at 5       at 6       at 7       at 8        at 16 effective cores')
        for m,h in zip(['stratified','second sample','whole 2-6'],hours):
            print(f'{m:<17} {h:7.2f}    '+''.join(f'{h/n:7.2f}h   ' for n in [5,6,7,8,16]))
        print('Initial compilation and archive replay excluded. These are sampled projections.')
    return hours
if __name__=='__main__':projection()
