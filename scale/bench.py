"""Benchmark end-to-end checks. Each trial runs in a fresh process.
Run samples.py first. A successful runtime check alone produces no Lean proof.
"""
import sys,os,json,subprocess as sp,time
from pathlib import Path
from build import here,out,env
from certify import run
d=here/'inputs'
results=here/'measure'
results.mkdir(exist_ok=True)
def trial(label,m=None,args=None,tag='leaf',rep=0):
    if args is None:
        meta=json.loads((d/(label+'.json')).read_text())
        count=meta['rows'];n=meta['window']
        args=[tag,m,str(n),str(count),str(d/(label+'.txt'))]
    else:
        count=n=None
        meta={'visits':None}
    fn=results/f'{tag}-{m}-{label}-{rep}.log'
    r=run([out/'ticket',*args],here,fn,env)
    rec=dict(trial=tag,mode=m,window=n,label=label,rows=count,calls=meta['visits'],repeat=rep,**r)
    text=fn.read_text().strip()
    if count is not None:
        a,b,c,ns=text.split()
        assert a==m and (int(b),int(c))==(n,count)
        rec['check_s']=round(int(ns)/1e9,6)
    print(json.dumps(rec),flush=True)
def profile(label,op):
    n=json.loads((d/(label+'.json')).read_text())['window']
    trial(label,op,args=[op,str(n),str(d/(label+'.txt'))],tag='stages')
def negative():
    x=(d/'controls17.txt').read_text()
    for name,n,k,t in [('bad_length',17,2,x+'\n'+x),('bad_row',17,2,x.replace(' 8194','',1)),('bad_window',19,2,x),('empty',17,0,''),('bad_number',17,2,x.replace(' 8194',' xyz',1)),('bad_king',17,2,x.replace(' 6 ',' -1 ',1))]:
        f=results/(name+'.txt');f.write_text(t)
        p=sp.run([out/'ticket','leaf','reference',str(n),str(k),f],capture_output=True,text=True)
        assert p.returncode and 'Rejected leaf' in p.stdout+p.stderr,(name,p)
        print(json.dumps({'rejected':name}),flush=True)
if __name__=='__main__':
    for group in sys.argv[1:]:
        if group=='smoke':
            trial('grid',args=['grid'])
            for n in (17,18):
                for m in ['prices','bitboard','reference']:trial(f'controls{n}',m)
            negative()
        if group=='scale':
            for k in [1,8,32,128,512]:
                for m in ['prices','bitboard','reference']:
                    trial(f'mix18_{k}',m)
        if group=='time':
            for k in [0,1,2]:
                for tag in ['original','baseline','leaf']:
                    trial('mix18_32','reference',tag=tag,rep=k)
            for op in ['slow','profile']:profile('pilot18',op)
        if group=='broad':
            for n in (17,18):
                for m in ['prices','bitboard']:trial('uniform'+str(n),m)
            for label in ['promo18','retry18','large18']:trial(label,'bitboard')
        if group=='slices':
            for label,p in [('single',[0,0,0,0,0,3,0,1]),('small',[0,0,0,0,3,9]),('next',[0,0,0,0,0,3])]:
                trial(label,args=['subtree','9',*map(str,p)])
