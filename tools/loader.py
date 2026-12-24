"""Check load fields and promotion alternatives for both replay trees."""

import argparse
import re
import subprocess as sp
import time
from pathlib import Path
from build import (
    ARCHIVE,
    LOADER,
    plugin,
    LOADING,
    environment,
    verify_build,
    record,
    validate,
    replay_files,
    load_files,
    table_files,
)

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--proof", type=Path, default=ARCHIVE)
p.add_argument("--out", type=Path, default=LOADER)
phase = p.add_mutually_exclusive_group()
phase.add_argument("--prepare-only", action="store_true")
phase.add_argument("--link-only", action="store_true")
phase.add_argument(
    "--emit-bridge", action="store_true", help="emit ReplayTables.lean for context inspection"
)
args = p.parse_args()
proof = args.proof.resolve()
out = args.out.resolve()
out.mkdir(exist_ok=True, parents=True)
env = environment(out, proof)
if not args.emit_bridge:
    build_id = verify_build()
    if not args.prepare_only:
        validate(proof / "replay.json", build_id, replay_files(proof))


def run(cmd, wd=out, log=None):
    t = time.monotonic()
    r = sp.run(cmd, cwd=wd, env=env, capture_output=True, text=True)
    txt = r.stdout + r.stderr
    if log:
        (out / log).write_text(txt)
    print(cmd[0], log or cmd[-1], round(time.monotonic() - t, 2), txt[:1500], flush=True)
    if r.returncode:
        r.check_returncode()
    if "sorryAx" in txt:
        raise RuntimeError("unproved goal")


def compile_module(name, wd=out, flags=()):
    run(
        [
            "lean",
            "-s",
            "131072",
            "-j1",
            "-DwarningAsError=true",
            *flags,
            "-o",
            out / (name + ".olean"),
            name + ".lean",
        ],
        wd,
        name + ".log",
    )


if not (args.link_only or args.emit_bridge):
    so = plugin(LOADING)
    for n in (17, 18):
        name = "CheckLoad" + str(n)
        src = [
            "import Stalemate.Bitboard.Loader.ProbeAll",
            "open Chess Chess.Generator Chess.Generator.Scan Ticket BitSearch.Correct.Physical",
            "set_option maxRecDepth 10000",
            "set_option maxHeartbeats 1000000",
        ]
        leaves = [
            node
            for node in (proof / "order.txt").read_text().splitlines()
            if node.startswith(f"Block{n}L")
        ]
        if not leaves:
            raise ValueError(f"No replay blocks for window {n}")
        for node in leaves:
            leaf = proof / (node + ".lean")
            literal = re.search(r"^def input := (.+)$", leaf.read_text(), re.M).group(1)
            src.extend(
                [
                    f"namespace Copy{leaf.stem}",
                    f"def rows := data {literal}",
                    "theorem good : checkAll rows=true := by native_decide",
                    f"end Copy{leaf.stem}",
                ]
            )
        src.append(f"#print axioms Copy{leaf.stem}.good")
        (out / (name + ".lean")).write_text("\n".join(src) + "\n")
        compile_module(name, flags=["--plugin=" + str(so)])
    record(out / "load.json", build_id, load_files(out))

if not args.prepare_only:
    if not args.emit_bridge:
        validate(out / "load.json", build_id, load_files(out))
    name = "ReplayTables"
    src = [
        "import Replay",
        "import CheckLoad17",
        "import CheckLoad18",
        "open BitSearch.Correct.Physical",
        "set_option maxRecDepth 10000",
        "set_option maxHeartbeats 1000000",
        "namespace Replay",
    ]
    for node in (proof / "order.txt").read_text().splitlines():
        if node.startswith("Block"):
            rhs = f"Copy{node}.good"
        elif node.startswith("Branch"):
            l, r = re.findall(r"^import (\w+)$", (proof / (node + ".lean")).read_text(), re.M)
            rhs = f"check_append good{l} good{r}"
        elif node == "Replay":
            for lbl, node in re.findall(
                r"^def (odd|even) := (\w+)\.rows$", (proof / "Replay.lean").read_text(), re.M
            ):
                src.extend(
                    [
                        f"theorem {lbl}Tables : checkAll {lbl}=true := good{node}",
                        f"#print axioms {lbl}Tables",
                    ]
                )
            continue
        else:
            raise ValueError(node)
        src.append(f"theorem good{node} : checkAll {node}.rows=true := {rhs}")
    if sum("Tables : checkAll" in line for line in src) != 2:
        raise RuntimeError("Unexpected replay format")
    src.append("end Replay")
    (out / (name + ".lean")).write_text("\n".join(src) + "\n")
    if not args.emit_bridge:
        compile_module(name)
        record(out / "tables.json", build_id, table_files(proof, out))
