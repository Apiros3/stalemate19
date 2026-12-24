"""Check the handwritten Lean graph once and link its native entry points."""

import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".build"
LIB = BUILD / "lib"
NATIVE = BUILD / "native"
LOG = BUILD / "logs"
ARCHIVE = BUILD / "replay"
LOADER = BUILD / "loader"
FULL = BUILD / "full"
# Lean 4.19 looks up initialize_<file stem> when opening a plugin.
# The stem must match the generated C symbol for the full module name.
REPLAY = "Stalemate.Certificate.Replay.TicketQuick"
LOADING = "Stalemate.Bitboard.Loader.ProbeAll"
COVERAGE = "Stalemate.Certificate.Packet"


def plugin(module):
    return NATIVE / (module.replace(".", "_") + ".so")


PLUGINS = {plugin(m).name: m for m in (REPLAY, LOADING, COVERAGE)}
PLUGINS["frontier"] = "Stalemate.Certificate.Frontier"
ROOTS = (
    "Stalemate",
    "Stalemate.Certificate.Assembly",
    "Stalemate.Certificate.Transfer.TicketTransfer",
    "Stalemate.Certificate.Frontier",
)
FLAGS = ["-s", "262144", "-j1", "-DwarningAsError=true"]
CFLAGS = ["-fPIC", "-O3", "-DLEAN_EXPORTING", "-fno-semantic-interposition", "-DNDEBUG"]


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(2**20), b""):
            h.update(block)
    return h.hexdigest()


def environment(*extra):
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [LIB, *extra])), TMPDIR=str(BUILD))


def version():
    v = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.19.0," not in v:
        raise RuntimeError(f"Expected Lean 4.19.0, got {v}")
    return v


def graph():
    sources = {
        ".".join(p.relative_to(ROOT).with_suffix("").parts): p
        for p in sorted((ROOT / "Stalemate").rglob("*.lean"))
    }
    sources["Stalemate"] = ROOT / "Stalemate.lean"
    deps = {}
    for name, file in sources.items():
        text = file.read_text()
        imports = re.findall(r"^import\s+([\w.]+)", text, re.M)
        deps[name] = {m for m in imports if m.split(".")[0] not in {"Lean", "Init", "Std"}}
        missing = deps[name] - sources.keys()
        if missing:
            raise ValueError(f"{name} imports unknown modules {missing}")
        if re.search(
            r"\b(sorry|admit|axiom|unsafe|native_decide|bv_decide|ofReduceBool|extern|implemented_by)\b",
            text,
        ):
            raise ValueError(f"Unexpected proof shortcut or native extension in {file}")
    return sources, deps


def closure(deps, roots):
    found, todo = set(), list(roots)
    while todo:
        n = todo.pop()
        if n not in found:
            found.add(n)
            todo.extend(deps[n])
    return found


def order(deps):
    import graphlib

    names = list(graphlib.TopologicalSorter(deps).static_order())
    unused = set(names) - closure(deps, ROOTS)
    if unused:
        raise ValueError(f"Unreachable modules: {sorted(unused)}")
    return names


def run(cmd, log):
    proc = subprocess.run(
        cmd,
        env=environment(),
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    log.write_text(proc.stdout)
    if proc.returncode or "sorryAx" in proc.stdout or "Lean.ofReduceBool" in proc.stdout:
        raise RuntimeError(f"{log.name}\n{proc.stdout[:3000]}")


def paths(name):
    return (LIB / (name.replace(".", "/") + ".olean"), NATIVE / (name + ".o"))


def build(jobs):
    for d in [LIB, NATIVE, LOG]:
        d.mkdir(parents=True, exist_ok=True)
    stamp = BUILD / "verified.json"
    stamp.unlink(missing_ok=True)
    sources, deps = graph()
    names = order(deps)
    native = closure(deps, PLUGINS.values())
    toolchain = version()
    print(toolchain, flush=True)
    print(f"Checking {len(names)} modules, {len(native)} with native code", flush=True)
    hashes = {n: digest(f) for n, f in sources.items()}
    keys = {}
    for n in names:
        # The ordered dependency hashes bind each object to all imported sources.
        key = [
            toolchain,
            FLAGS,
            CFLAGS,
            n,
            hashes[n],
            n in native,
            [keys[m] for m in sorted(deps[n])],
        ]
        keys[n] = hashlib.sha256(json.dumps(key).encode()).hexdigest()

    def compile_one(n):
        ol, obj = paths(n)
        ol.parent.mkdir(parents=True, exist_ok=True)
        c = NATIVE / (n + ".c")
        tag = LOG / (n + ".json")
        outputs = [ol, obj] if n in native else [ol]
        if tag.exists() and all(p.is_file() for p in outputs):
            info = json.loads(tag.read_text())
            if info == [keys[n], *map(digest, outputs)]:
                return info
        tag.unlink(missing_ok=True)
        cmd = ["lean", *FLAGS, "-o", ol]
        if n in native:
            cmd.extend(["-c", c])
        run([*cmd, sources[n].relative_to(ROOT)], LOG / (n + ".log"))
        if n in native:
            run(["leanc", *CFLAGS, "-c", c, "-o", obj], LOG / (n + ".cc.log"))
        info = [keys[n], *map(digest, outputs)]
        tag.write_text(json.dumps(info))
        return info

    finished, running, pending, failures = {}, {}, set(names), []
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = sorted(n for n in pending if deps[n] <= finished.keys())
            for n in ready[: jobs - len(running)]:
                running[pool.submit(compile_one, n)] = n
                pending.remove(n)
            if not running:
                break
            for job in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                n = running.pop(job)
                try:
                    finished[n] = job.result()
                except Exception as error:
                    failures.append(n)
                    print(f"FAILED {n}: {error}", flush=True)
                else:
                    print(f"[{len(finished)}/{len(names)}] {n}", flush=True)
    if failures or pending:
        raise RuntimeError(f"Failed: {failures}. Blocked modules: {len(pending)}")
    for target, module in PLUGINS.items():
        objects = [paths(n)[1] for n in sorted(closure(deps, [module]))]
        opts = ["-shared"] if target.endswith(".so") else ["-O3"]
        run(["leanc", *opts, "-o", NATIVE / target, *objects], LOG / (target + ".log"))
    if hashes != {n: digest(f) for n, f in graph()[0].items()}:
        raise RuntimeError("Proof sources changed during the build")
    inventory = {str(paths(n)[0].relative_to(BUILD)): finished[n][1] for n in names}
    inventory.update({str((NATIVE / t).relative_to(BUILD)): digest(NATIVE / t) for t in PLUGINS})
    stamp.write_text(
        json.dumps(
            dict(lean=toolchain, sources=hashes, artifacts=inventory), sort_keys=True, indent=2
        )
        + "\n"
    )
    print("Proof modules and native checkers ready.")


def verify_build():
    stamp = BUILD / "verified.json"
    if not stamp.exists():
        raise RuntimeError("Run ./verify build first")
    data = json.loads(stamp.read_text())
    if data["lean"] != version() or data["sources"] != {
        n: digest(p) for n, p in graph()[0].items()
    }:
        raise RuntimeError("Source or compiler changed. Run ./verify bootstrap again.")
    for f, h in data["artifacts"].items():
        if digest(BUILD / f) != h:
            raise RuntimeError(f"Changed build artifact: {f}")
    return digest(stamp)


def record(stamp, build_id, files):
    """Save a completed phase. Each phase also records the preceding stamp."""
    state = {"build": build_id, "files": {f.name: digest(f) for f in files}}
    stamp.write_text(json.dumps(state, sort_keys=True, indent=2) + "\n")


def validate(stamp, build_id, files):
    if not stamp.is_file():
        raise RuntimeError(f"Missing {stamp}. Run ./verify bootstrap.")
    saved = json.loads(stamp.read_text())
    if saved["build"] != build_id or saved["files"] != {f.name: digest(f) for f in files}:
        raise RuntimeError(f"Stale {stamp}. Run ./verify bootstrap.")


def module_files(directory, names):
    return [directory / (n + ext) for n in names for ext in (".lean", ".olean")]


def replay_files(proof):
    order = proof / "order.txt"
    names = order.read_text().splitlines()
    if not names or names[-1] != "Replay":
        raise ValueError("Incomplete replay order")
    files = [order, *module_files(proof, names)]
    if proof == ARCHIVE:
        files.extend(ROOT / "data" / f"window{n}.txt" for n in (17, 18))
    return files


def load_files(loader):
    return module_files(loader, ["CheckLoad17", "CheckLoad18"])


def table_files(proof, loader):
    return [proof / "replay.json", loader / "load.json", *module_files(loader, ["ReplayTables"])]


def transfer_files(loader):
    return [loader / "tables.json", *module_files(loader, ["ArchiveResult"])]


def check_tables(proof, loader, build_id):
    validate(proof / "replay.json", build_id, replay_files(proof))
    validate(loader / "load.json", build_id, load_files(loader))
    validate(loader / "tables.json", build_id, table_files(proof, loader))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--graph", action="store_true", help="validate imports without compiling")
    mode.add_argument("--check", action="store_true", help="validate existing build hashes")
    args = parser.parse_args()
    if args.jobs <= 0:
        parser.error("Expected a positive worker count")
    if args.check:
        verify_build()
    elif args.graph:
        modules, edges = graph()
        print(len(order(edges)), "reachable Lean modules")
    else:
        build(args.jobs)
