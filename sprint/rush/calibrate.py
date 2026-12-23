"""Measure sustained throughput on this machine with the actual native search."""
import argparse, csv, io, os, subprocess, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from collections import defaultdict
from statistics import median

BASE=Path(__file__).resolve().parent.parent
TESTS={2:32,3:128,4:512,5:1024,6:1024}
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=10)
    parser.add_argument('--smoke',action='store_true',help='quick installation check only')
    a=parser.parse_args()
    if a.jobs<1:parser.error('--jobs must be positive')
    os.chdir(BASE)
    if not Path('out/RushVectorTiming').exists():parser.error('build the checker first')
    vectors=defaultdict(list)
    for line in Path('hold/sample.txt').read_text().splitlines():
        k=int(line.split()[0])
        if k in TESTS and len(vectors[k])<TESTS[k]: vectors[k].append(line)
    ref=0
    for k,n in TESTS.items():
        rows=list(csv.DictReader(Path(f'rush/pilot/{k}.csv').open()))
        if len(vectors[k])!=n or len(rows)!=n: raise ValueError('missing calibration data')
        ref+=sum(int(r['ns']) for r in rows)/1e9
    with tempfile.TemporaryDirectory(dir=BASE) as tmp:
        subset=Path(tmp)/'sample.txt'
        selected=[s for k in TESTS for s in vectors[k]]
        if a.smoke:selected=vectors[6][:16]
        subset.write_text('\n'.join(selected)+'\n')
        def worker(j):
            start=time.monotonic()
            groups=list(TESTS)
            j%=len(groups)
            cmd=['out/RushVectorTiming','1024',str(subset),*map(str,groups[j:]+groups[:j])]
            out=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,check=True)
            rows=list(csv.DictReader(io.StringIO(out.stdout)))
            if len(rows)!=len(selected) or any(r['ok']!='true' for r in rows):
                raise ValueError('incomplete calibration')
            return time.monotonic()-start
        print(f'{a.jobs} workers, each checking {len(selected)} full pawn configurations',flush=True)
        start=time.monotonic()
        with ThreadPoolExecutor(a.jobs) as pool: times=list(pool.map(worker,range(a.jobs)))
        elapsed=time.monotonic()-start
    print(f'All checks passed in {elapsed:.1f} seconds. Median worker time {median(times):.1f} seconds.')
    if a.smoke:return
    rate=ref*a.jobs/elapsed
    from rush_report import projection
    costs=projection(False)
    print(f'Throughput equivalent to {rate:.2f} benchmark cores')
    print(f'Projected coverage time {min(costs)/rate:.1f} to {max(costs)/rate:.1f} hours')
    print(f'With a 25% scheduling and thermal margin, allow {1.25*max(costs)/rate:.1f} hours.')
    print('These figures exclude installation and the initial archive build. They are estimates.')
if __name__=='__main__':main()
