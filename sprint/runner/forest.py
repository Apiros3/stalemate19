#!/usr/bin/env python3
"""Generate, check, and join Lean certificates for the repaired search.

A root is a batch followed by zero or more child indices. Omitting --root
joins all 19 batches. Every prefix width and all interval concatenations
are rechecked in Lean. Counts used for scheduling have no logical role.
"""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile
import time

HERE = Path(__file__).resolve().parent
SPRINT = HERE.parent
BASE = SPRINT.parent
ROOT = BASE / 'StalemateFast' if (BASE / 'StalemateFast').is_dir() else BASE
OUT = SPRINT / 'out'
PLUGIN = OUT / 'RushPlugin.so'
PRELUDE = '''open Chess Chess.Cpp Chess.Generator Chess.Generator.Scan Ticket Sprint.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
'''


def options():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory', type=Path)
    p.add_argument('--root', type=int, nargs='+', default=[])
    p.add_argument('--units', type=int, default=100, help='approximate packets per batch')
    p.add_argument('--credits', type=Path, help='optional lines BATCH UNITS replacing --units')
    p.add_argument('--plan', type=Path, help='explicit plan with lines BATCH [PATH...] WIDTH')
    p.add_argument('--span', type=int, default=1, help='maximum interval length in explicit plans')
    p.add_argument('--pack', type=int, default=24, help='maximum slices per native call')
    p.add_argument('--no-archive', action='store_true', help='verify all rows directly')
    p.add_argument('--direct-batches', nargs='+', type=int, default=[], help='batches without archive')
    p.add_argument('--archive', type=Path, default=BASE / 'scale/proofAll')
    p.add_argument('--loader', type=Path, default=BASE / 'value/loaderProof')
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--resume', action='store_true')
    modes = p.add_mutually_exclusive_group()
    modes.add_argument('--emit', action='store_true', help='create all Lean sources and a schedule')
    modes.add_argument('--worker', action='store_true', help='claim unbuilt packets from a shared --emit directory')
    modes.add_argument('--join-only', action='store_true', help='require valid packets, build joins')
    modes.add_argument('--shard', nargs=2, metavar=('INDEX', 'TOTAL'), type=int)
    a = p.parse_args()
    if min(a.jobs, a.span, a.units, a.pack) < 1:
        p.error('jobs, span, units, pack must be positive')
    if a.shard and not 0 <= a.shard[0] < a.shard[1]:
        p.error('shard index must be in [0, total)')
    if a.root and (a.root[0] >= 19 or min(a.root) < 0):
        p.error('invalid root')
    if set(a.direct_batches) - set(range(19)):
        p.error('invalid direct batch')
    if a.credits and a.plan:
        p.error('--credits applies to automatic plans')
    for key in ['directory', 'archive', 'loader']:
        setattr(a, key, getattr(a, key).resolve())
    return a


def rows(path):
    for line in path.read_text().splitlines():
        line = line.partition('#')[0].strip()
        if line:
            yield list(map(int, line.split()))


def plan(a):
    start = tuple(a.root)
    widths = {} if start else {(): 19}
    fees = {}
    if a.plan:
        for *p, w in rows(a.plan):
            q = tuple(p)
            if not p or min(*p, w) < 0 or q in widths:
                raise ValueError(f'invalid or repeated plan node {q}')
            widths[q] = w
    else:
        credits = {b: a.units for b in range(19)}
        if a.credits:
            for b, n in rows(a.credits):
                if b not in credits or n <= 0:
                    raise ValueError('invalid batch or allocation')
                credits[b] = n
        starts = [start] if start else [(b,) for b in range(19)]
        with tempfile.NamedTemporaryFile(mode='w', dir=a.directory) as inp:
            for q in starts:
                print(credits[q[0]], *q, file=inp)
            inp.flush()
            s = sp.check_output([OUT / 'SprintFrontier', inp.name], text=True)
        for row in s.splitlines():
            key, data = row.split('|')
            q = tuple(map(int, key.split()))
            credit, *weights = map(int, data.split())
            widths[q] = len(weights)
            total = max(1, sum(weights))
            fees[q] = [credit * w/total for w in weights]
    if start not in widths:
        raise ValueError('selected root needs a plan entry')
    for q in widths:
        if q != start and (q[:len(start)] != start or q[-1] >= widths.get(q[:-1], 0)):
            raise ValueError(f'missing parent or index out of range at {q}')
    return widths, fees


def atomic(path, content):
    if path.exists() and path.read_text() == content:
        return
    with tempfile.NamedTemporaryFile(mode='w', dir=path.parent, delete=False) as f:
        f.write(content)
    os.replace(f.name, path)


def ordered_slices(a, widths, fees, q):
    i = 0
    while i < widths[q]:
        if q+(i,) in widths:
            yield from ordered_slices(a, widths, fees, q+(i,))
            i += 1
            continue
        k = 1
        fee = fees[q][i] if q in fees else 1
        while i+k < widths[q] and q+(i+k,) not in widths:
            if q in fees:
                if fee + fees[q][i+k] > 1.0:
                    break
                fee += fees[q][i+k]
            elif k >= a.span:
                break
            k += 1
        # Top intervals may cover several batches in explicit plans.
        batches = [q[0]] if q else list(range(i, i+k))
        archive = not a.no_archive and any(b not in a.direct_batches for b in batches)
        yield (q, i, k), fee, archive
        i += k


def pack(a, slices):
    group, cost, archived = [], 0.0, None
    for x, fee, use in slices:
        if group and (len(group) >= a.pack or use != archived or
                      (not a.plan and cost + fee > 1.15)):
            yield group, cost, archived
            group, cost = [], 0.0
        group.append(x)
        cost += fee
        archived = use
    if group:
        yield group, cost, archived


def term(x):
    q, i, k = x
    return f'⟨{list(q)}, {i}, {k}⟩'


def schedule(a):
    start = tuple(a.root)
    widths, fees = plan(a)
    definitions, leaves, levels, item = {}, [], defaultdict(list), {}

    def add(name, src, deps=(), archive=False):
        if name in definitions:
            raise ValueError(name)
        definitions[name] = dict(source=src, deps=list(dict.fromkeys(deps)), archive=archive)

    for group, cost, archive in pack(a, ordered_slices(a, widths, fees, start)):
        fingerprint = hashlib.sha256(repr((group, archive)).encode()).hexdigest()[:20]
        name = 'SprintPacket' + fingerprint
        leaves.append((cost, name))
        src = ('import Replay\n' if archive else '') + 'import RushPlugin\n' + PRELUDE
        cache = 'Replay.odd Replay.even' if archive else '[] []'
        entries = ',\n  '.join(map(term, group))
        src += f'''namespace {name}
def slices : List Slice := [
  {entries}]
theorem checked : packet {cache} slices=true := by native_decide
#print axioms checked
end {name}
'''
        for index, (q, i, k) in enumerate(group):
            item[q, i] = (k, name, index)
        add(name, src, archive=archive)

    def generate(q):
        name = 'SprintForest' if q == start else 'SprintNode' + ''.join('_'+str(n) for n in q)
        deps, body, intervals, used = [], [], [], set()
        width = widths[q]
        func = f'child {list(q)}'
        i, archive = 0, False
        while i < width:
            label = 'from' + str(i)
            if q+(i,) in widths:
                dep = generate(q+(i,))
                k = 1
                expr = f'single (p:={list(q)}) (i:={i}) {dep}.checked'
            else:
                k, dep, idx = item[q, i]
                if dep not in used:
                    used.add(dep)
                    if definitions[dep]['archive']:
                        archive = True
                        method = 'reduce_packet Replay.oddReference Replay.evenReference'
                    else:
                        method = 'direct'
                    body.append(f'private theorem valid{dep} : {dep}.slices.all correct=true :=\n  {method} {dep}.checked')
                expr = f'Sprint.Cert.select valid{dep} {idx} (x:={term((q, i, k))}) rfl'
            deps.append(dep)
            body.append(f'theorem {label} : rangeOK ({func}) {i} {k}=true :=\n  {expr}')
            intervals.append((i, k, label))
            i += k
        while len(intervals) > 1:
            nxt = []
            for j in range(0, len(intervals)-1, 2):
                i, k, left = intervals[j]
                s, t, right = intervals[j+1]
                if s != i+k:
                    raise ValueError('noncontiguous join')
                label = f'join{i}_{k+t}'
                body.append(f'''theorem {label} : rangeOK ({func}) {i} {k+t}=true :=
  rangeJoin (f:={func}) (base:={i}) (i:={k}) (j:={t}) {left} {right}''')
                nxt.append((i, k+t, label))
            intervals = nxt + ([intervals[-1]] if len(intervals)%2 else [])
        full = intervals[0][2] if intervals else '(by rfl)'
        if q:
            body.append(f'''theorem arity : Sprint.Cert.size {list(q)}=some {width} := by native_decide
theorem checked : Split.good {q[0]} {list(q[1:])}=true :=
  assemble (n:={width}) arity {full}''')
        else:
            body.append(f'theorem checked : LeastStalemate 19 := Sprint.Cert.finish {full}')
        src = 'import RushAssembly\n' + ('import ArchiveResult\n' if archive else '')
        src += ''.join('import '+dep+'\n' for dep in dict.fromkeys(deps))
        src += PRELUDE + f'namespace {name}\n' + '\n'.join(body)
        src += f'\n#check checked\n#print axioms checked\nend {name}\n'
        add(name, src, deps, archive)
        levels[len(q)].append(name)
        return name

    generate(start)
    schedule = {}
    strict = a.worker or a.shard or a.join_only
    for name, task in definitions.items():
        dst = a.directory / (name+'.lean')
        src = task['source']
        if strict:
            if not dst.is_file() or dst.read_text() != src:
                raise ValueError(f'missing or changed {name}, run --emit with these parameters first')
        else:
            atomic(dst, src)
        schedule[name] = dict(sha256=hashlib.sha256(src.encode()).hexdigest(),
                              imports=task['deps'], archive=task['archive'])
    content = json.dumps(schedule, indent=1, sort_keys=True)+'\n'
    manifest = a.directory/'schedule.json'
    if strict:
        if not manifest.is_file() or manifest.read_text() != content:
            raise ValueError('inconsistent schedule, run --emit first')
    else:
        atomic(manifest, content)
    return definitions, [name for _, name in sorted(leaves, reverse=True)], levels


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(2**20), b''):
            h.update(block)
    return h.hexdigest()


class Runner:
    def __init__(self, a, tasks):
        self.a = a
        self.tasks = tasks
        self.d = a.directory
        self.keys = {}
        # Paths to outputs take precedence over loose development files.
        self.paths = [HERE/'proof', OUT, SPRINT, HERE, SPRINT/'end', SPRINT/'walk', SPRINT/'fee', SPRINT/'promo', SPRINT/'rush', SPRINT/'rushplan', SPRINT/'rushwalk', SPRINT/'rushchecks',
                      BASE/'estimate', BASE/'rapid/out', BASE/'scale/out',
                      ROOT/'.extension', BASE/'latest/StalemateFast/.extension',
                      ROOT/'.formal', ROOT/'.checked', ROOT/'StalemateVerification/.build',
                      *[BASE/x for x in ['bridge', 'step', 'value', 'simulation', 'invariant']]]
        self.paths = [d for d in self.paths if d.is_dir()]
        self.caches = [a.loader, a.archive]
        if not PLUGIN.is_file():
            raise FileNotFoundError(f'{PLUGIN} is missing, build RushPlugin first')
        if (HERE/'proof').is_dir():
            proof = HERE/'proof/confirmed.json'
            if not proof.is_file():
                raise ValueError('run runner/recheck.py to completion first')
            checked = json.loads(proof.read_text())
            if digest(PLUGIN) != checked['plugin']:
                raise ValueError('plugin changed, rerun runner/recheck.py')
            for name, signature in checked['source'].items():
                file = next((d/(name+'.lean') for d in self.paths if (d/(name+'.lean')).is_file()), None)
                if not file or digest(file) != signature:
                    raise ValueError(f'{name} changed, rebuild RushPlugin and rerun runner/recheck.py')
        if any(x['archive'] for x in tasks.values()):
            for m, folder in [('Replay', a.archive), ('ArchiveResult', a.loader)]:
                obj = folder/(m+'.olean')
                if not obj.is_file():
                    raise FileNotFoundError(f'missing {obj}, build archive or pass --no-archive')
        if not (a.worker or a.shard):
            for m in ['RushAssembly', 'RushEq', 'Repair']:
                if not any((d/(m+'.olean')).is_file() for d in self.paths):
                    raise FileNotFoundError(f'compile {m}.lean before joining packets')
        base = hashlib.sha256(sp.check_output(['lean', '--version']))
        base.update(digest(PLUGIN).encode())
        # Hash the actual imported outputs in directory priority order. Ignore
        # compiled development utilities trailing the verified core paths.
        names = set()
        for folder in self.paths:
            for file in sorted(folder.glob('*.olean')):
                if file.name in names:
                    continue
                names.add(file.name)
                base.update(file.name.encode())
                base.update(digest(file).encode())
        archive = base.copy()
        if any(x['archive'] for x in tasks.values()):
            for folder in self.caches:
                for file in sorted(folder.glob('*.olean')):
                    archive.update(file.name.encode())
                    archive.update(digest(file).encode())
        for name, task in tasks.items():
            h = archive.copy() if task['archive'] else base.copy()
            h.update(task['source'].encode())
            for child in task['deps']:
                h.update(self.keys[child].encode())
            self.keys[name] = h.hexdigest()

    def check(self, name, require=False):
        a, d, task = self.a, self.d, self.tasks[name]
        path = d/(name+'.lean')
        obj, stamp, log = [d/(name+tail) for tail in ['.olean', '.stamp', '.log']]
        key = self.keys[name]
        with (d/(name+'.lock')).open('a') as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | (fcntl.LOCK_NB if a.worker else 0))
            except BlockingIOError:
                return 'claimed'
            if path.read_text() != task['source']:
                raise ValueError(f'{name} changed after scheduling')
            if require or a.resume or a.worker or a.shard:
                if obj.is_file() and stamp.is_file() and stamp.read_text() == key+' '+digest(obj):
                    return 'reused'
                if require:
                    raise ValueError(f'missing or stale packet {name}')
            stamp.unlink(missing_ok=True)
            # Do not expose a partial olean to joins. The lock is inherited
            # by Lean so a killed scheduler cannot duplicate a running job.
            tmp = d/(name+'.new.olean')
            tmp.unlink(missing_ok=True)
            paths = [*self.paths, *self.caches, d]
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), TMPDIR=str(d))
            cmd = ['lean', '-j1', '-s', '262144', '-DwarningAsError=true',
                   '--plugin='+str(PLUGIN), '-o', tmp, path.name]
            t = time.monotonic()
            with log.open('wb') as fd:
                p = sp.Popen(cmd, stdout=fd, stderr=sp.STDOUT, cwd=d, env=env,
                             pass_fds=(lock.fileno(),))
                _, code, usage = os.wait4(p.pid, 0)
                p.returncode = os.waitstatus_to_exitcode(code)
            text = log.read_text(errors='replace')
            if p.returncode or 'sorryAx' in text or not tmp.is_file():
                tmp.unlink(missing_ok=True)
                raise ValueError(f'{name} failed ({p.returncode})\n{text[:2200]}')
            if path.read_text() != task['source']:
                raise ValueError(f'{name} changed during compilation')
            os.replace(tmp, obj)
            atomic(stamp, key+' '+digest(obj))
            return dict(node=name, wall=round(time.monotonic()-t, 4),
                        cpu=round(usage.ru_utime+usage.ru_stime, 4), rss_KiB=usage.ru_maxrss)

    def launch(self, pool, names, require=False):
        counts = defaultdict(int)
        jobs = [pool.submit(self.check, name, require) for name in names]
        try:
            for job in as_completed(jobs):
                result = job.result()
                if isinstance(result, str):
                    counts[result] += 1
                else:
                    counts['compiled'] += 1
                    print(json.dumps(result), flush=True)
        except BaseException:
            for job in jobs:
                job.cancel()
            raise
        print(json.dumps(dict(counts)), flush=True)


def main():
    a = options()
    started = time.monotonic()
    a.directory.mkdir(exist_ok=True, parents=True)
    tasks, leaves, levels = schedule(a)
    print(f'{len(leaves)} packets, {len(tasks)-len(leaves)} joins, '
          f'{sum(tasks[n]["archive"] for n in leaves)} packets using archive', flush=True)
    if a.emit:
        return
    runner = Runner(a, tasks)
    with ThreadPoolExecutor(a.jobs) as pool:
        if a.shard:
            i, n = a.shard
            runner.launch(pool, leaves[i::n])
        else:
            runner.launch(pool, leaves, a.join_only)
            if not a.worker:
                for level in sorted(levels, reverse=True):
                    runner.launch(pool, levels[level])
                print((a.directory/'SprintForest.log').read_text())
    print('Elapsed seconds', round(time.monotonic()-started, 3))


if __name__ == '__main__':
    main()
