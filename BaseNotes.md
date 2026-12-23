# Shortest stalemate in chess · Lean 4.19.0

**Lean has verified both search windows for every archived row. The minimum is still conditional on complete candidate coverage.** The positive 19-ply witness is unconditional. The archive has 29,825 rows at 17 plies and 189,870 at 18 plies. These are the two parity windows of the reduction, which also handles shorter games.

The main result in [ArchiveResult.lean](value/loaderProof/ArchiveResult.lean) has the following type, with the names opened in that file.

```lean
theorem Replay.minimum_if_covered
    (complete : Ticket.cover Replay.odd Replay.even = true) :
    Chess.LeastStalemate 19
```

The [final inspection](Results/inspect/inspect.log) shows the unconditional archive theorem, the two local coverage proofs, the remaining hypothesis and their axiom dependencies. [Inspect.lean](Results/inspect/Inspect.lean) imports all three proof trees. The parameter asks whether **every candidate required by the proved Lean generator occurs in its corresponding archive**. An omitted row could still matter. Running the solver on all rows cannot establish this inclusion. The coverage programs check it separately. This package contains proofs for subtrees and leaves the global inclusion open.

## What Lean established

| Result | Where to inspect |
|---|---|
| The initial board, square and identity maps, occupancy masks, geometry, attacks, en passant, promotions, castling and king safety satisfy the invariants used by the bitboard traversal. | [Board proof](invariant/BoardInvariant.md), [attacks](invariant/Attack.md), [GeoRule](invariant/GeoRule.lean) |
| The optimized and indexed searches agree on the found bit under the checked geometry and loading conditions. The proof accounts for the interrupted pass, restart and cache hits with arbitrary indexing. It allows different visit counts when these do not affect the decision. | [Search proof](simulation/Simulation.md), [ProbeEquivalence](simulation/ProbeEquivalence.lean) |
| The reserve, pricing checks, and the search result on decoded input agree with the corresponding definitions in the formal reduction. | [Reserve](scale/Reserve.md), [TicketQuick](scale/TicketQuick.lean), [TicketTransfer](bridge/TicketTransfer.lean) |
| Each window passes the audit and the reference search rejects every archived row. The loader checks cover the promotion alternatives. The fast and reference restart decisions agree on each row. | [Replay](scale/proofAll/Replay.lean), [loader](value/Loader.md), [archive result](value/loaderProof/ArchiveResult.lean) |
| The optimized coverage pass computes the same Boolean as the formal generator's coverage predicate, including for arbitrary child ranges. | [RapidCoverage](rapid/RapidCoverage.lean), [range composition](scale/TicketRange.lean), [subset transfer](scale/TicketLocal.lean) |

The original logical reduction is described in [Proof.md](Formal/Proof.md). The theorem `exhaustive_both` concerns the Lean generator. It does not assert that the separate archive contains the generated lists. `Replay.finish` in the intermediate replay file uses a more general interface. The final transfer via `Replay.oddReference` and `Replay.evenReference` discharges the search obligations and needs no simulation hypothesis in `Replay.minimum_if_covered`.

## Trust and scope

The structural proofs in the 165-module extension use standard Lean axioms at most. [The fresh build](Results/fresh.log) and [the final incremental build](Results/speed.log) cover the extension, including the last three traversal modules. The 75 underlying formal modules have [a separate build](Formal/Results/strict.log). The explicit witness `Chess.upper` uses no axioms.

The numerical leaf proofs use `native_decide`. Their axiom reports include `Lean.ofReduceBool`, so they trust the Lean compiler, generated native code, native toolchain and runtime in addition to the kernel. Use a clean source build on a trusted machine. There are no supplied binaries or precompiled proof objects. Cached objects and stamps are for resuming your own trusted build.

Each row has 23 integer fields. Lean decodes the literal inputs, checks the window and row count, computes the price proposal, performs the required numerical audit and runs the recursive solver. A balanced tree concatenates the actual lists. Loader checks are connected by definitional equality on the same input. The checker consumes no C++ answer, visit count, hash digest, or asserted coverage flag. The C++ data provide candidate inputs and historical timings. Search equivalence compares the two Lean programs. No claim is made about the semantics of a compiled C++ binary.

## Measurements

| Task | Result |
|---|---|
| Complete archive replay, 216 leaves, 214 joins and one final module | 18,183.4 CPU seconds (about 5.05 core-hours), peak 653.5 MiB for one Lean worker |
| Pilot with five workers | 224.156 s elapsed, all 17-ply rows plus 512 sampled 18-ply rows |
| Resumed run with seven workers | 2953.737 s elapsed, reusing the 17-ply work. The two runs together took about 52.96 minutes of measured wall time excluding time between them. |
| Static loader leaves, run separately | 13.49 s and 78.17 s elapsed |
| Extra-large 18-ply row | 90.38 s in the compiled checker. The archived C++ traversal recorded 136,400,724 visits on that row. |
| Coverage for 637,686 pawn vectors that yield no required rows | 26.901 s elapsed with two workers, 12 ranges and four levels of assembly |
| Coverage for a nonempty branch against the full archive | 6.682 s elapsed with one worker, all 19 children of the selected parent |

The archive replay CPU total counts each final proof task once. Wall times include compilation of the generated proof modules. Preparation of the native tools, loader tests, final linkage and coverage are separate. The historical C++ run used 2,016 CPU seconds. The Lean replay used about 9.02 times that amount, including its audits and Lean proof construction. This is a workload comparison across runs on shared hardware. Those runs included different work.

The 32-row reference-mode timing test had median times of 6.628 s in the original implementation, 3.316 s with shared proposals, and 0.951 s in the final checker. The checker rejected all six malformed inputs. A missing sibling and removal of the required rows also failed. See [negative tests](Results/negative.txt), [accounting](scale/validation.log), [control data](scale/smoke3.jsonl), [individual timings](scale/timing.jsonl), [pilot](scale/fastCert.log), [full log](scale/allCert.log), [loader timings](value/prep.log) and [component benchmarks](simulation/speed/Speed.md).

The two coverage examples have very different costs per pawn vector. Early rejections dominate the large example. The small example reaches expensive officer and endpoint checks. The [profiling counts](value/census/counts.csv) suggest 323,029,354 pawn vectors and 2,455,082,914 king and mode checks before deeper tests. This diagnostic used exported Lean tables with a C++ counter. There is no reliable full coverage time estimate.

## Reproduce the checks

For a single command, use `bash run_checks.sh pilot` to run the build with a 174-row demonstration, or `JOBS=7 bash run_checks.sh archive` to replay all rows. Both commands finish with two local coverage examples. The script defaults to two workers. The individual stages follow.

Use Linux, Lean and leanc 4.19.0, Python 3.10 or newer, and Bash. Run from the extracted StalemateFast directory. Decrease the worker counts for limited memory. Verify the manifest before rebuilding, since rebuilding creates and updates files.

```bash
sha256sum --quiet -c SHA256SUMS
python3 StalemateVerification/check.py --jobs 4 --keep
python3 check_new.py 4
python3 check_formal.py 3
python3 check_extension.py 2
python3 scale/build.py 4
python3 rapid/build_speed.py
python3 scale/samples.py --full
python3 scale/bench.py smoke
python3 scale/certify.py bitboard scale/inputs/full17.txt scale/inputs/full18.txt scale/proofAll --jobs 7 --size 1024 --resume
python3 value/certTables.py
python3 scale/finalize.py
```

The last command produces the conditional theorem and unconditional results for the archive. The optional command `python3 scale/account.py` audits the distributed timing logs and checks the row literals against the input order. For further measurements use `python3 scale/bench.py time scale broad slices`. The results in `scale/measure` include intentionally corrupt inputs for regression tests.

### Small runs and coverage samples

After building the native tools, these commands run without the full archive replay.

```bash
python3 scale/certify.py reference scale/inputs/mix17_512.txt scale/inputs/mix18_512.txt scale/proofRef --size 128 --jobs 1
bash scale/tests/tree.sh
python3 scale/forest.py scale/proofRef scale/forestLarge --plan scale/tests/expanded.plan --root 9 0 0 0 --span 12 --jobs 2 --empty
python3 scale/certify.py bitboard scale/tests/prefix17.txt scale/tests/prefix18.txt scale/proofPrefix --size 64 --jobs 1
python3 scale/coverage.py scale/proofPrefix scale/prefixCoverage --root 8 0 7 6 14 0 17 21 --width 19 --span 5 --rapid --jobs 1
```

The empty-archive check proves a stronger result, `Forest.anyArchive`, for this subtree. The nonempty test checks membership against the 174 supplied candidate rows. The following command repeats the nonempty test against all 219,695 rows after the full replay.

```bash
python3 scale/coverage.py scale/proofAll scale/archiveCoverage --root 8 0 7 6 14 0 17 21 --width 19 --span 19 --rapid --jobs 1
```

[The vector counts](scale/tests/Census.lean) are checked separately. The standalone executable `rapid/out/rapid --width - 9 0 0 0` reports the number of immediate children of a prefix. Supplying the two window filenames instead of `--width -` runs the prefix. Supplying `- -` checks against empty archives. Standalone executable timings are diagnostics.

### Global coverage and final assembly

These are commands for **outstanding** work. With no selected root, the target is all 19 batches. Use `--emit` to inspect the source without running the full calculation.

```bash
python3 scale/forest.py scale/proofAll scale/globalProof --emit
python3 scale/forest.py scale/proofAll scale/globalProof --jobs 7 --resume
python3 scale/finish.py scale/globalProof
```

For finer scheduling pass the same `--plan FILE` to each forest command. A line lists the batch, zero or more child indices, then the width. Each subdivided child needs a subdivided parent. Omitted branches are run in full. The arity test and interval joins prevent a scheduling mistake from proving an incomplete range. [An example](scale/tests/expanded.plan) subdivides a local root. Global plans start at the batch level.

For separate workers on a shared build, first emit the whole plan. Give each worker a distinct `--shard I N --resume` for zero-based indices I below N. Then run with `--join-only` and the same plan and span. A missing task blocks assembly. [tree.sh](scale/tests/tree.sh) exercises this workflow on a small example. `finish.py` requires a proof with the global type and cannot consume a subtree theorem.

For historical context see [FormalStage.md](FormalStage.md), [Previous.md](Previous.md) and the base project. The status and commands above supersede the earlier reports.
