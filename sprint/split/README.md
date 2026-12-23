# Parallel certificates for the repaired search

For the timed allocation, use `bash run_sprint.sh full` from `sprint/`. The commands
below also show how to construct custom schedules.

Run the commands below from `sprint/` with Lean 4.19.0 and Python 3.10 or
later on Linux. The base proof tree, the `scale` and `rapid` builds, and the
extension proofs must already be available. The default cache uses
`scale/proofAll/Replay.olean` and `value/loaderProof/ArchiveResult.olean`.
Use `--archive DIR --loader DIR` to select different output directories.

## Prepare and test

```sh
python3 sbuild.py SprintPlugin SprintFrontier
python3 split/recheck.py
python3 split/forest.py runs/smoke --root 9 0 0 0 0 3 --units 3 --no-archive --jobs 2
```

The second command elaborates the changed proof chain from Lean sources and
writes its outputs to `split/proof/`. Keep the build inputs fixed during a run.
Rebuild both the plugin and the proofs after changing those inputs. The
native plugin has to come from the same sources as the proof. A release check
should use fresh build directories, including the prerequisite modules.

The smoke run proves only `Split.good 9 [0,0,0,0,3] = true`. To exercise
nested joins, use `--plan split/example.plan --span 9 --pack 4` in place
of `--units 3`. Removing `--no-archive` exercises the cache. Changing 29
to 28 in a copy of the example plan should make Lean reject the arity.

## Full run

```sh
python3 split/forest.py runs/full --units 128 --jobs 16 --resume
```

With no `--root`, the generator requires all 19 batches. Only a successful
final `SprintForest.lean` check with `SprintForest.checked : LeastStalemate 19`
constitutes the assembled result. The proof uses `native_decide`, which adds
`Lean.ofReduceBool` to the trust assumptions. The Lean compiler, linked native
code and runtime therefore matter. Never load untrusted shared objects or
compiled Lean files.

The scheduler estimates relative branch sizes by ignoring pawn collisions and
capture budgets. It treats `--units` as the approximate number of work units
per batch. A file passed with `--credits` can override individual allocations
with lines of two integers, batch number and units. Increase the allocation
for unusually expensive batches. Use `--plan` for a manual tree of splits.
Each line gives a batch, zero or more child indices and the width. Include
all split parents, starting at the chosen root. Indices are zero-based.
`--span` bounds each interval length for manual plans. `--pack` bounds the
number of intervals sharing one native call and one pair of archive indexes.

`--no-archive` verifies every generated row directly. `--direct-batches 8 9`
does this for selected batches when using automatic plans. Both modes still
run the reference checker on every cache miss. They can be expensive for
branches with many rows.

## Shared workers

Use a shared filesystem supporting POSIX advisory locks and atomic rename.
Every worker needs the same toolchain and frozen build outputs. Use identical
partition and cache options at every stage.

```sh
python3 split/forest.py runs/full --units 128 --emit
python3 split/forest.py runs/full --units 128 --worker --jobs 8
python3 split/forest.py runs/full --units 128 --join-only --jobs 16 --resume
```

Run the middle command on each worker host. Each worker claims free packets,
skips valid or currently locked packets, and exits after scanning the queue.
After all workers finish, the final command checks the packet stamps and
assembles the proof. If interrupted, repeat the worker step to reclaim
abandoned jobs. Static assignment is also available with `--shard INDEX TOTAL`
instead of `--worker`, with INDEX from 0 through TOTAL minus one.
A complete local `--resume` run can recover a partial distributed run.

`schedule.json` records source hashes, dependencies and cache mode. Per-module
logs and stamps accompany the generated files. Hashes detect changed inputs
and artifacts for incremental builds. Proof coverage follows from
`SprintAssembly.lean`. Each packet is reduced to the same reference predicate,
adjacent intervals join by `Ticket.rangeJoin`, and every split arity is
checked against `Split.children`. Finally `Split.gather` and `Split.complete`
reconstruct the original theorem.
