# Stalemate in 19 plies

## Verification status

The new Lean checker reaches the 24-hour target **in projection**. It took 169.1 seconds on six workers to certify batch 18, the final one of 19 zero-indexed batches. This is one of the cheapest batches. The global lower bound remains open until the other 18 batches finish and Lean checks the final join. The upper bound already has a 19-ply witness.

The formal result for the full run should be `SprintForest.checked : Chess.LeastStalemate 19`. The checked result in `sprint/results/runs/batch18/SprintForest.log` is only `Split.good 18 [] = true`. Batch numbers identify groups of pawn configurations. Each batch handles both the 17- and 18-ply windows of the reduction.

## Measured costs and planning estimates

The figures below apply to coverage with an existing checked archive. CPU hours sum the time spent on all cores. The 12-effective-core column models 75% utilization of a 16-core machine. It also allows for each core to run somewhat slower than the benchmark host. All projections assume comparable sustained per-core performance.

| Source of estimate | CPU hours including allowance | Hours at 16 effective cores | Hours at 12 effective cores |
|---|---:|---:|---:|
| 162,074 observations with promotions sampled separately | 152.22 | 9.51 | 12.69 |
| 72,590 observations in a second sample | 143.88 | 8.99 | 11.99 |
| Complete searches of 2,720 pawn vectors in batches 2–6, other batches from the first estimate | 154.34 | 9.65 | 12.86 |

The largest estimate requires about 6.44 effective cores to finish in 24 hours. A slower CPU, memory contention, exceptional branches or load imbalance could extend the run. These are planning scenarios. The full run has not been timed. A fresh build adds compilation and replay of the archive. The previous archive replay alone used 5.05 CPU hours.

In the recorded trials, 38,248 observations matched by sample, batch, stride and ordinal used 384.97 CPU seconds with the prior search and 17.74 seconds with the optimized search, a 21.70× aggregate speedup. The earlier timings for group a used a membership-only callback. Its incomplete batch 11 run is excluded and the repaired rerun is included. The current checker uses the repaired callback throughout.

## Reproduction

Use Linux, Lean 4.19.0, Python 3.10 or later, and a working Lean native toolchain. Run these commands from the extracted `StalemateFast` directory. For 16 workers, budget room for the workers plus space for the OS and filesystem cache. Individual pilot workers peaked at approximately 870 MiB. The complete proof tree may need more.

```sh
sha256sum -c SHA256SUMS
bash sprint/run_sprint.sh report
```

The report reads existing records without rebuilding. For a clean source build and the full run, use the following commands.

```sh
JOBS=6 bash sprint/run_sprint.sh bootstrap
bash sprint/run_sprint.sh demo
bash sprint/run_sprint.sh plan
JOBS=16 bash sprint/run_sprint.sh full
```

On a previously built archive tree with the same base sources, use `bash sprint/run_sprint.sh build` in place of `bootstrap`. The demo checks the subtree containing the old coverage counterexample. The plan creates Lean source files and a schedule without certifying them. Full mode executes the schedule and joins the results. Repeat full mode to resume on unchanged inputs. Rebuild in a new directory if the source or toolchain changes. The supplied historical logs and generated sources do not bypass computation. No compiled Lean artifacts are needed from this distribution.

For an independent replay of just batch 18, use `JOBS=6 bash sprint/run_sprint.sh batch18` after building. Use `sprint/split/README.md` for explicit subtrees, shared storage or different schedules. The default full schedule uses 3,529 packets and 1,067 joins. It uses direct verification for batch 18. The other 18 batches share a pair of indexes within each packet and verify every cache miss.

## Why the optimized checker suffices

The old condition requiring every generated row to occur in the C++ archive is **false**. The previous counterexample put a king and bishop on f1. The C++ side discarded the overlapping placement while the Lean generator retained it. The explanation, counterexample proof and original timings are in `estimate/`. The old base notes are historical and their comments on the old coverage condition have been superseded.

The new code follows the existing search. It reuses move masks, caches attack and cost calculations, works directly on the occupancy bitboards for many tests, delays board construction, and shares proposal calculations across the two windows. The promotion update changes how the four masks are computed. The proof preserves the reference branch result even on unusual inputs. No sample, timing assumption or newly guessed pruning rule is needed to justify dropping a branch.

1. `sprint/SprintEq.lean` proves `Sprint.work_eq` for arbitrary callbacks and work items. The separate equivalence lemmas cover enumeration, promotions, officer recursion, end tests, pricing, geometry, weighted decisions, matching and the two windows.
2. `estimate/Repair.lean` justifies the cache hit using the archive proofs. A miss runs the reference verifier. The old counterexample subtree now passes, as recorded in `sprint/repairtest.log`.
3. `sprint/split/SprintAssembly.lean` proves packet reduction, exact child counts and the join to `LeastStalemate 19`. The planner and timing sampler have no logical role. All 30 modules in the repair and optimization chain were rechecked. See `sprint/check4.log`.
4. These equivalence and assembly theorems report only `propext`, `Classical.choice` and `Quot.sound`. Concrete certificates use `native_decide` and therefore add `Lean.ofReduceBool`. The compiler, linked native code and runtime are trusted. The kernel alone does not replay those computations.

## Timing method and limitations

The sampler counts pawn vectors separately by batch. The primary sample uses up to 2,048 uniform reservoir draws per promotion stratum. The second uses up to 1,024 per batch. The Lean benchmark traverses every sampled vector to count qualifying assignments, then times systematically spaced assignments using the process CPU clock. For each group, multiply the mean time by the qualifying count and by the ratio of population size to sampled vectors. Enumeration is measured separately with an always-successful search callback. This slightly double-counts promotion expansion. Both sample projections use the same enumeration estimate. Empty sampled groups count as zero search cost and still incur the enumeration cost. The secondary sample found no assignments in batch 9. The primary sample found some there. Both sampled zero assignments in batch 18, which was subsequently certified in full.

The whole-vector cross-check replaces both components in batches 2–6 with complete timed traversals. It uses the same reservoir as the second sample. The whole-vector pilot timings total about 300 CPU seconds. The pilot Lean proofs cover 1,392 of those vectors, totaling 177.59 CPU seconds in the executable and 191.67 CPU seconds as native certificates. The full projection includes an explicit allowance of 10 CPU seconds per packet and 3 per join, or 10.69 CPU hours. The allowance is a planning assumption. It provides no statistical guarantee. The full batch 18 proof cost 903.74 CPU seconds including joins.

The packaged sprint layer was rebuilt from source against the existing compiled base. It produced the same 30 source signatures and full schedule, and the archive-miss demo passed again. The logs are in `sprint/results/rebuild/`.

The `sprint/results/` folder contains replayable Lean sources, logs and schedules. The sample timings, proof modules and benchmark scripts are in `sprint/`. Run `bash sprint/replicate.sh` after building in a disposable copy to replace the timing CSVs and pilot proof records. This extra diagnostic uses g++ and x86 POPCNT. The precomputed population tables are input only to that diagnostic. The search proof always uses the Lean generator. The recorded full-batch and demo logs remain independent of this resampling.
