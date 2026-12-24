"""Generate and optionally check a balanced Lean proof tree over exact archived inputs.
A completed row tree by itself has no claim of candidate coverage.
"""

import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import subprocess as sp
import time
from pathlib import Path
from build import (
    ARCHIVE,
    ROOT,
    environment,
    plugin,
    REPLAY,
    verify_build,
    digest,
    record,
    replay_files,
)


def run(op, wd, log, settings):
    t = time.monotonic()
    with log.open("wb") as fd:
        p = sp.Popen(op, cwd=wd, env=settings, stdout=fd, stderr=sp.STDOUT)
        _, status, ru = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
    if p.returncode:
        raise ValueError(
            f"{op[-1]} returned {p.returncode}\n" + log.read_text(errors="replace")[:1800]
        )
    return dict(
        wall=round(time.monotonic() - t, 5),
        cpu=round(ru.ru_utime + ru.ru_stime, 5),
        rss_KiB=ru.ru_maxrss,
    )


pre = """open Chess Chess.Generator Chess.Generator.Scan Ticket
"""


class Tree:
    def __init__(self, opts):
        self.opt = opts
        self.d = opts.directory.resolve()
        self.d.mkdir(parents=True, exist_ok=True)
        if self.d == ARCHIVE and (
            opts.mode != "bitboard"
            or opts.odd.resolve() != ROOT / "data/window17.txt"
            or opts.even.resolve() != ROOT / "data/window18.txt"
        ):
            raise ValueError("Use a separate output directory for custom inputs")
        self.mode = opts.mode
        self.tasks = []
        self.key = verify_build() if not opts.emit else ""
        self.env = environment(self.d)

    def submit(self, name, src, dependent=(), level=0):
        # Include every descendant's source in the incremental build key.
        token = hashlib.sha256(
            (src + self.key + "".join(dep[1] for dep in dependent) + str(self.opt.plain)).encode()
        ).hexdigest()
        path = self.d / (name + ".lean")
        if not path.exists() or path.read_text() != src:
            path.write_text(src)
        self.tasks.append((level, name, token))
        return (name, token, level)

    def leaf(self, n, i, rs):
        label = f"Block{n}L{i:05d}"
        val = json.dumps("\n".join(rs))
        src = f"""import Stalemate.Certificate.Replay.TicketQuick
{pre}namespace {label}
def input := {val}
def rows := data input
theorem computation : Quick.check .{self.mode} {n} {len(rs)} input=true := by native_decide
theorem valid : Pass .{self.mode} {n} rows := Quick.certify computation
theorem count : rows.length={len(rs)} := Quick.count_ok computation
#print axioms valid
end {label}
"""
        return self.submit(label, src)

    def window(self, n, path):
        rs = path.read_text().splitlines()
        if not rs:
            raise ValueError("Empty window")
        if any(len(s.split(" ")) != 23 or any(str(int(v)) != v for v in s.split(" ")) for s in rs):
            raise ValueError("Expected 23 canonical integer fields per line")
        k = self.opt.size
        q = [
            (self.leaf(n, j, rs[i : i + k]), len(rs[i : i + k]))
            for j, i in enumerate(range(0, len(rs), k))
        ]
        j = 0
        while len(q) > 1:
            pairs = []
            for i in range(0, len(q) - 1, 2):
                (l, a), (r, b) = q[i : i + 2]
                x, y = l[0], r[0]
                label = f"Branch{n}B{j:05d}"
                src = f"""import {x}
import {y}
{pre}namespace {label}
def rows := {x}.rows ++ {y}.rows
theorem valid : Pass .{self.mode} {n} rows := merge {x}.valid {y}.valid
theorem count : rows.length={a+b} := Quick.join_count {x}.count {y}.count
end {label}
"""
                pairs.append((self.submit(label, src, [l, r], 1 + max(l[2], r[2])), a + b))
                j += 1
            if len(q) % 2:
                pairs.append(q[-1])
            q = pairs
        return q[0][0]

    def generate(self):
        (self.d / "replay.json").unlink(missing_ok=True)
        self.inputs = [digest(f) for f in (self.opt.odd, self.opt.even)]
        o, e = self.window(17, self.opt.odd), self.window(18, self.opt.even)
        a, b = o[0], e[0]
        src = f"""import {a}
import {b}
{pre}namespace Replay
def odd := {a}.rows
def even := {b}.rows
theorem oddAudit : Chess.Cpp.Victim.Audited odd Propose.pot := audits {a}.valid
theorem evenAudit : Chess.Cpp.Victim.Audited even Propose.pot := audits {b}.valid
#check {a}.count
#check {b}.count
#print axioms oddAudit
#print axioms evenAudit
"""
        if self.mode == "reference":
            src += f"""theorem finish (coverage : cover odd even=true) : LeastStalemate 19 :=
  Ticket.minimum {a}.valid {b}.valid coverage
#print axioms finish
"""
        if self.mode == "bitboard":
            src += f"""theorem grid : BitSearch.Fast.Load.boardPrices BitSearch.geometry=true := by native_decide
theorem combined (coverage : cover odd even=true) : accelerated=true :=
  accelerated_join {a}.valid {b}.valid coverage grid
theorem finish (coverage : cover odd even=true) (s : SoundOn 17) (t : SoundOn 18) :
    LeastStalemate 19 := bitMinimum {a}.valid {b}.valid coverage s t
#print axioms finish
#print axioms combined
"""
        src += "end Replay\n"
        self.submit("Replay", src, [o, e], max(o[2], e[2]) + 1)
        (self.d / "order.txt").write_text("".join(n + "\n" for l, n, t in sorted(self.tasks)))

    def build(self, task):
        level, name, token = task
        target = self.d / (name + ".olean")
        stamp = self.d / (name + ".stamp")
        if (
            self.opt.resume
            and target.exists()
            and stamp.exists()
            and stamp.read_text() == token + " " + digest(target)
        ):
            return dict(name=name, resumed=True)
        stamp.unlink(missing_ok=True)
        op = ["lean", "-s", "131072", "-j1", "-DwarningAsError=true"]
        if not self.opt.plain and (
            name.startswith("Block") or (name == "Replay" and self.mode == "bitboard")
        ):
            op += ["--plugin=" + str(plugin(REPLAY))]
        op += ["-o", target, name + ".lean"]
        log = self.d / (name + ".log")
        result = run(op, self.d, log, self.env)
        if "sorryAx" in log.read_text():
            raise ValueError("unproved goal")
        stamp.write_text(token + " " + digest(target))
        return dict(name=name, level=level, **result)

    def compile(self):
        started = time.monotonic()
        records = []
        with cf.ThreadPoolExecutor(self.opt.jobs) as pool:
            for level in sorted({t[0] for t in self.tasks}):
                for future in cf.as_completed(
                    [pool.submit(self.build, t) for t in self.tasks if t[0] == level]
                ):
                    result = future.result()
                    print(json.dumps(result), flush=True)
                    records.append(result)
        print(
            json.dumps(
                dict(
                    tasks=len(records),
                    wall=round(time.monotonic() - started, 3),
                    cpu=round(sum(r.get("cpu", 0) for r in records), 3),
                    peak_worker_KiB=max(r.get("rss_KiB", 0) for r in records),
                )
            )
        )
        if self.inputs != [digest(f) for f in (self.opt.odd, self.opt.even)]:
            raise RuntimeError("Input rows changed during verification")
        record(self.d / "replay.json", self.key, replay_files(self.d))
        log = self.d / "Replay.log"
        if log.is_file():
            print(log.read_text())


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["prices", "reference", "bitboard"])
    p.add_argument("odd", type=Path)
    p.add_argument("even", type=Path)
    p.add_argument("directory", type=Path)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--size", type=int, default=64)
    for flag in ["plain", "emit", "resume"]:
        p.add_argument("--" + flag, action="store_true")
    opts = p.parse_args()
    if min(opts.jobs, opts.size) < 1:
        p.error("Positive size and worker count required")
    tree = Tree(opts)
    tree.generate()
    if not opts.emit:
        tree.compile()
