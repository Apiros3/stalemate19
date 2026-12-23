"""Regenerate proposal tables for all archived rows and test them in Lean."""
from pathlib import Path
import sys,subprocess as sp,concurrent.futures as cf,tempfile,gzip
from collect import collect
def rows(path):
    for n in (17,18):
        with gzip.open(path/f'cases{n}.txt.gz','rt') as f:
            for i,raw in enumerate(f,1):
                yield n,i,0,f'{n} {raw.strip()}\n'
                v=list(map(int,raw.split()))
                assert len(v)==23
                for j in range(8,16):
                    if 64<=v[j]<128:
                        v[j]+=192
                        yield n,i,1,f'{n} '+(' '.join(map(str,v)))+'\n'
                        break
def one(item):
    num,group=item
    proposals=sp.run([builder],input=''.join(r[-1] for r in group).encode(),stdout=sp.PIPE,check=True).stdout
    assert proposals.count(b'\n')==len(group)
    with tempfile.TemporaryDirectory(dir=work) as w:
        f=Path(w)/'prices.txt'
        f.write_bytes(proposals)
        result=sp.run([program,f],capture_output=True,text=True)
        if result.returncode:
            print('Failure in batch',num,group[0][:3],result.stderr[:200],result.stdout[:200],flush=True)
            raise RuntimeError('Table audit failure')
        expected=f'Checked fixed squares, task prices and move inequalities for {len(group)} configurations.'
        assert result.stdout.strip()==expected
        print(num,len(group),*group[0][:3],*group[-1][:3],flush=True)
    return len(group)
if __name__=='__main__':
    path=Path(sys.argv[1]).resolve()
    program=Path(sys.argv[2]).resolve()
    work=Path(sys.argv[3]).resolve()
    jobs=int(sys.argv[4])
    builder=work/'builder'
    collect(path/'src',b'',builder)
    data=list(rows(path))
    with cf.ThreadPoolExecutor(jobs) as pool:
        n=sum(pool.map(one,enumerate(data[i:i+2500] for i in range(0,len(data),2500))))
    print('Rows, promotion retries, checked configurations:',sum(a[2]==0 for a in data),sum(a[2] for a in data),n)
