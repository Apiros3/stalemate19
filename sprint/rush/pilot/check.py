"""Replay a prefix of each group as a native_decide certificate, including setup."""
from pathlib import Path
import os,sys,csv,time,subprocess,json,concurrent.futures
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent.parent/'runner'))
import forest
def check(group):
    i,n=group
    rows=list(csv.DictReader((root/f'{i}.csv').open()))[:n]
    assert len(rows)==n
    terms=[]
    for r in rows:
        q=[i]+list(map(int,r['path'].split()))
        assert len(q)==9 and r['ok']=='true'
        terms.append(f'⟨{q[:-1]}, {q[-1]}, 1⟩')
    text='import RushAssembly\nimport ArchiveResult\n'+forest.PRELUDE
    name=f'RushPilot{i}'
    text+=f'namespace {name}\ndef slices : List Slice := [\n  '+',\n  '.join(terms)+']\n'
    text+='theorem computed : packet Replay.odd Replay.even slices=true := by native_decide\n'
    text+='theorem checked : slices.all correct=true := reduce_packet Replay.oddReference Replay.evenReference computed\n'
    text+='#print axioms checked\nend '+name+'\n'
    source=root/(name+'.lean');source.write_text(text)
    a=forest.BASE
    b=forest.ROOT
    paths=[forest.HERE/'proof',forest.OUT,a/'rapid/out',a/'scale/out',b/'.extension',a/'latest/StalemateFast/.extension',b/'.formal',b/'.checked',b/'StalemateVerification/.build',a/'value/loaderProof',a/'scale/proofAll']
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),TMPDIR=str(root))
    t=time.monotonic()
    log=root/(name+'.log')
    with log.open('wb') as fd:
        p=subprocess.Popen(['lean','-j1','-s','262144','-DwarningAsError=true','--plugin='+str(forest.PLUGIN),'-o',name+'.olean',source.name],env=env,cwd=root,stdout=fd,stderr=subprocess.STDOUT)
        _,rc,usage=os.wait4(p.pid,0)
        p.returncode=os.waitstatus_to_exitcode(rc)
    if p.returncode or 'sorryAx' in log.read_text():raise RuntimeError(log.read_text()[:600])
    data=dict(batch=i,rows=n,search=sum(int(r['ns']) for r in rows)/1e9,certificate_cpu=usage.ru_utime+usage.ru_stime,peak_KiB=usage.ru_maxrss,wall=time.monotonic()-t)
    print(data,flush=True)
    (root/(name+'.json')).write_text(json.dumps(data)+'\n')
if __name__=='__main__':
    sizes={2:16,3:96,4:256,5:512,6:512}
    groups=[(i,sizes[i]) for i in map(int,sys.argv[1:])] or list(sizes.items())
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(check,groups))
