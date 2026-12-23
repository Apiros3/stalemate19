"""Replay native Lean tests after the project's normal object-file build."""
import os
import resource
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
os.chdir(here)
sys.path.insert(0, str(here.parent / 'scale'))
from build import env, expand, out

def call(*cmd):
    subprocess.run(cmd, check=True, env=run_env, cwd=here/'tests' if cmd[-1]=='PlainBench.lean' else here)

def child_cpu():
    times = resource.getrusage(resource.RUSAGE_CHILDREN)
    return times.ru_utime + times.ru_stime

with tempfile.TemporaryDirectory(dir=here) as tmp:
    run_env = {**env, 'LEAN_PATH': tmp + os.pathsep + env['LEAN_PATH'], 'TMPDIR': tmp}
    objects = []
    for module in ['PlainPlan', 'PlainFast', 'PlainQuick', 'MatchFast', 'CheckOffers', 'CheckFast', 'PlainBench']:
        dest = Path(tmp) / module
        cc = dest.with_suffix('.c')
        obj = dest.with_suffix('.o')
        call('lean', '-s', '131072', '-j1', '-DwarningAsError=true', '-o', dest.with_suffix('.olean'),
             '-c', cc, module + '.lean')
        call('leanc', '-O3', '-DNDEBUG', '-DLEAN_EXPORTING', '-fPIC',
             '-fno-semantic-interposition', '-c', cc, '-o', obj)
        objects.append(obj)
    linked = [out / (name + '.o') for name in sorted(expand(['ScanSolve', 'ScanMatchGo', 'WeightedTests']))]
    bench = Path(tmp) / 'bench'
    call('leanc', '-O3', '-o', bench, *objects, *linked)
    for suite in ('weight', 'match', 'plain'):
        answers = []
        times = []
        for mode in ('optimized', 'original'):
            start = child_cpu()
            output = subprocess.check_output([bench, suite, mode], env=run_env, text=True)
            times.append(child_cpu() - start)
            print(output, end='')
            print(f'{suite} {mode} total_cpu_s {times[-1]:.6f}', flush=True)
            answers.append([line.split()[5] for line in output.splitlines()])
        assert answers[0] == answers[1] and len(answers[0]) == (2 if suite == 'match' else 8)
        print(f'{suite} speedup {times[1]/times[0]:.2f}x', flush=True)
