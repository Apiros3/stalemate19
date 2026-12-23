"""Replay a deterministic subset. All counts and answers are recomputed.
The manifest contains 1-based row numbers, not search outcomes."""
from pathlib import Path
import concurrent.futures as cf, gzip,subprocess,sys,tempfile
root=Path(__file__).resolve().parent
binaries=Path(sys.argv[3]).resolve() if len(sys.argv)>3 else root
def load(directory):
    for n in (17,18):
        with gzip.open(root/f'pick{n}.gz','rt') as f:
            pick=set(map(int,f))
        with gzip.open(Path(directory)/f'cases{n}.txt.gz','rt') as f:
            for i,row in enumerate(f,1):
                if i in pick:
                    pick.remove(i)
                    yield f'{n} {row}'
        if pick:raise ValueError('Incomplete source archive')
def compare(item):
    num,rows=item
    with tempfile.TemporaryDirectory(dir=binaries) as d:
        target=Path(d)/'proposals'
        with target.open('w') as f:
            subprocess.run([binaries/'exportRows'],input=''.join(rows),text=True,stdout=f,check=True)
        proc=subprocess.run([binaries/'compare',target],capture_output=True,text=True)
        if proc.returncode:
            print(proc.stderr,proc.stdout[-360:])
            raise RuntimeError('Search mismatch')
        lines=proc.stdout.splitlines()
        if 'true' in proc.stdout:raise RuntimeError('Search found a solution')
        n,visits=map(int,(lines[-1].split()[1],lines[-1].split()[4]))
        print(num,len(rows),n,visits,flush=True)
        return len(rows),n,visits
def main():
    rows=list(load(sys.argv[1]))
    with cf.ThreadPoolExecutor(int(sys.argv[2])) as pool:
        output=list(pool.map(compare,enumerate(rows[i:i+2500] for i in range(0,len(rows),2500))))
    print('Total rows, configurations, nodes:',*(sum(x) for x in zip(*output)))
if __name__=='__main__':main()
