#!/usr/bin/env python3
"""Re-elaborate the Sprint and repair proofs against the installed base.

Run python3 rbuild.py RushPlugin SprintFrontier first from sprint/.
The only write destination here is sprint/runner/proof.
"""
import json
import os
import re
import subprocess as sp
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from forest import HERE, SPRINT, BASE, ROOT, PLUGIN, digest

PROOF = HERE/'proof'
MODULES = {p.stem: p for d in [SPRINT, SPRINT/'walk', SPRINT/'end',
                               SPRINT/'fee', SPRINT/'promo', SPRINT/'rush', SPRINT/'rushplan', SPRINT/'rushwalk', SPRINT/'rushchecks', HERE] for p in d.glob('*.lean')}
MODULES['Repair'] = BASE/'estimate/Repair.lean'


def main():
    PROOF.mkdir(exist_ok=True)
    stamp = PROOF/'confirmed.json'
    stamp.unlink(missing_ok=True)
    paths = [PROOF, BASE/'rapid/out', BASE/'scale/out', ROOT/'.extension',
             BASE/'latest/StalemateFast/.extension', ROOT/'.formal',
             ROOT/'.checked', ROOT/'StalemateVerification/.build']
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), TMPDIR=str(PROOF))
    order = []
    source = {}

    def visit(module):
        if module not in MODULES or module in source:
            return
        file = MODULES[module]
        source[module] = digest(file)
        for name in re.findall(r'^import (\w+)', file.read_text(), re.M):
            visit(name)
        order.append(module)

    visit('RushAssembly')
    plugin = digest(PLUGIN)
    for name in order:
        file = MODULES[name]
        obj = PROOF/(name+'.olean')
        print('Checking', name, flush=True)
        res = sp.run(['lean', '-j1', '-s', '262144', '-DwarningAsError=true',
                      '-o', obj, file.name], cwd=file.parent, env=env,
                     stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        (PROOF/(name+'.log')).write_text(res.stdout)
        if res.returncode or 'sorryAx' in res.stdout:
            raise SystemExit(res.stdout or f'Lean rejected {name}')
        if name in ('RushAssembly', 'RushEq'):
            print(res.stdout, end='')
    for name in source:
        if source[name] != digest(MODULES[name]):
            raise SystemExit(f'{name} changed during checking')
    if digest(PLUGIN) != plugin:
        raise SystemExit('RushPlugin.so changed during checking')
    stamp.write_text(json.dumps(dict(source=source, plugin=plugin), indent=2)+'\n')
    print('Verified', len(order), 'modules')


if __name__ == '__main__':
    main()
