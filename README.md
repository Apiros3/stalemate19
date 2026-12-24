# stalemate19

**The shortest stalemate from the standard starting position takes 19 plies.** That is nine moves by each player followed by White’s tenth move. Lean 4.19.0 checked the full result on 23 December 2026 under the [rules formalized here](StalemateVerification/Lean/Chess.lean).

```lean
SprintForest.checked : Chess.LeastStalemate 19
```

The [19-ply game](StalemateVerification/Lean/Loyd.lean) shows that stalemate is possible in 19 plies. The full search rules out every shorter game. The [definition of `LeastStalemate`](StalemateVerification/Lean/Search.lean#L171) combines both claims.

## Full verification

All 19 batches passed. The runner compiled **1,742 search packets and 580 joins**, including the final theorem. A separate Lean file imported the completed proof and checked its type.

- [Final proof source](sprint/results/rush/full-2026-12-23/SprintForest.lean) and [Lean output](sprint/results/rush/full-2026-12-23/SprintForest.log)
- [Import and type check](sprint/results/rush/full-2026-12-23/CheckResult.lean) and [axiom report](sprint/results/rush/full-2026-12-23/CheckResult.log)
- [Full run log](sprint/results/rush/full-2026-12-23/full.log) and [calibration](sprint/results/rush/full-2026-12-23/calibration.log)

**Trust assumptions.** Lean reports `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. The search uses `native_decide`, so the result relies on the Lean compiler, linked native code, native toolchain and runtime as well as the kernel. The commands below regenerate the proof objects from source.

## Repository guide

- [Formal reduction](Formal/Proof.md) and [archive replay](BaseNotes.md) describe earlier stages. Their open coverage question was resolved by the full Rush run above.
- [Archive inputs](scale/inputs/), [replay generator](scale/certify.py) and [loader checks](value/certTables.py) supply the base computation. Bootstrap regenerates the individual archive blocks, branches and loader checks.
- [Rush equivalence](sprint/rush/RushEq.lean), [assembly](sprint/runner/RushAssembly.lean) and [runner](sprint/runner/forest.py) connect the search to the final theorem.
- [Reference results](sprint/results/rush/) include the demo, batch 18 and calibration records. GitHub Actions checks the release data and report. The full Lean verification runs locally.

## Running on a laptop

Use Linux x86-64, Lean 4.19.0 with its native compiler, Bash and Python 3.10 or later. Linux was tested here. On Windows, use a suitable Linux environment such as Ubuntu under WSL2. Keep the extracted directory in the Linux home directory for local file access. The package contains source and recorded results. You build the native code locally.

From the root of a fresh checkout, check the files and view the recorded estimates.

```bash
sha256sum -c SHA256SUMS
bash sprint/run_rush.sh report
```

For a first build, allow extra time for compilation and the previous archive replay. The latter used about 5.05 CPU hours on the reference host.

```bash
JOBS=6 bash sprint/run_rush.sh bootstrap
```

If the same base archive proofs and libraries have already been built in this tree, use `bash sprint/run_rush.sh build` instead. The demo verifies the subtree containing the f1 overlap missed by the original C++ archive.

```bash
bash sprint/run_rush.sh demo
JOBS=10 bash sprint/run_rush.sh calibrate
```

Calibration launches ten independent workers, each checking 2,720 complete pawn configurations in rotated batch order. It measures sustained throughput relative to the same sample on the reference host, reports a time range, and adds a separate 25% planning margin. It generally takes a few minutes. Testing with eight workers can be useful if ten workers cause memory pressure or sustained throttling. Run the laptop plugged in, with sleep disabled and other heavy programs closed. The machine must stay awake for the long run. The number of logical CPU threads alone does not determine throughput.

Start the full coverage proof with the desired worker count.

```bash
JOBS=10 bash sprint/run_rush.sh full
```

The same command resumes completed tasks if the inputs, build and toolchain are unchanged. Logs are in `sprint/runs/rush-full/`. Only a successful final Lean check of `SprintForest.checked : Chess.LeastStalemate 19` in that directory establishes the complete result under the stated trust assumptions. The earlier Sprint scripts are preserved for comparison. Use `run_rush.sh` for this version.

To generate the schedule alone, use `bash sprint/run_rush.sh plan`. To reproduce the earlier batch 18 benchmark, use `JOBS=7 bash sprint/run_rush.sh batch18`. That run is independent of the full run and uses a different directory. The package does not contain compiled proof objects. Rebuilding the full proof will recompute that batch.

### Watch a full run

From a second terminal in the same checkout, run the following command. Press Ctrl+C to close the display while verification continues.

```bash
watch -n 5 python3 sprint/progress.py
```

The display counts checkpoint files. The runner validates them on resume. Packet costs vary, so the percentage does not predict time remaining. Check the runner exit status and final log at `sprint/runs/rush-full/SprintForest.log` locally after completion.

## Measured runtime and estimates

The 23 December run used ten workers on an Intel Core Ultra 7 265U under Ubuntu on WSL2. The initial build and archive replay took about 62 minutes with six workers.

| Full verification after setup | Time |
|---|---:|
| Calibration forecast | 5.6–6.2 hours |
| Runner elapsed time | 18,557.354 seconds (5 h 09 min) |
| Wall clock, 16:42:16 to 22:19:56 GMT | 5 h 37 min 40 s |

The log records both timings. It does not explain the difference. Use the wall clock duration for planning on similar hardware.

### Original benchmark projections

All three projections assume comparable CPU performance to the reference host and an existing archive build. An effective core means the sustained speed of one CPU core in our benchmark. An individual laptop core may be faster or slower.

| Estimate | CPU hours | 5 effective cores | 6 effective cores | 7 effective cores | 8 effective cores |
|---|---:|---:|---:|---:|---:|
| 162,074 sampled assignments, promotions separated | 53.94 | 10.8 h | 9.0 h | 7.7 h | 6.7 h |
| 72,590 assignments in a second sample | 56.44 | 11.3 h | 9.4 h | 8.1 h | 7.1 h |
| Complete vectors in batches 2–6, other batches from the first estimate | 59.27 | 11.9 h | 9.9 h | 8.5 h | 7.4 h |

These scenarios have overlapping data and provide no statistical guarantee. Performance may vary with processor architecture, available power, cooling, memory contention and rare expensive branches. The time for the slowest work items can matter near the end.

The new sample benchmarks force both archive indexes before timing assignments. The production checker initializes an index only on first use within a packet. The model separately budgets 10 CPU seconds per packet and 3 per join. The new schedule has 1,742 packets and 580 joins, giving 5.32 CPU hours of overhead. The projection retains the 12.09 CPU-hour enumeration estimate from the previous release, including some promotion work also timed in the search. Empty sampled groups are assigned zero search work and still incur enumeration cost.

The strongest matched comparison uses all assignments in 2,720 complete pawn configurations from the five most expensive groups. The old and new executable runs took 300.47 and 99.93 CPU seconds respectively. The separate native Lean proof pilot, on identical sets of 1,392 complete configurations, took 191.67 and 98.34 CPU seconds including proof compilation. The pilot uses many more explicitly listed paths per certificate than typical production packets. The whole-vector timing and native certificate timing measure different costs.

## Evidence and verification

- `sprint/rush/RushSame.lean` and `RushInput.lean` prove which row fields and tests may be shared between the two ply windows. The code keeps separate capture evaluations when the available move budget changes.
- `sprint/rush/RushEq.lean` proves `rushWork_eq` for arbitrary work items and callbacks. The new officer recursion, costs, request masks, weighted cover and plain cover have individual equivalence lemmas. `sprint/runner/RushAssembly.lean` checks the reduction from each packet to the reference predicate, the split arities and the final composition theorem.
- The cache checks every miss by the reference verifier. The old membership-only condition was false. The earlier counterexample and repair are in `estimate/`. The old historical notes describe prior versions.
- `sprint/rush/formal.log` records the 43-module recheck. The search equivalence and assembly lemmas use only `propext`, `Classical.choice` and `Quot.sound`. Concrete computations use `native_decide`, which adds `Lean.ofReduceBool`. This trusts the Lean compiler, linked native code, native toolchain and runtime.
- `sprint/rush/summary.log` gives the model calculations. The complete new batch 18 and demo sources and logs are under `sprint/results/rush/`. Batch 18 took 143.2 seconds elapsed on seven workers and 773.4 CPU seconds together. The demo is a separate partial result for batch 11.
- `sprint/rush/pilot/` contains the five pilot proofs, exact paths, CPU timings and logs. `bash sprint/rush/replicate.sh` regenerates benchmark records in a built copy. Run this in a separate copy to preserve the reference timings for local calibration.

The previous release's method and figures are in `SprintNotes.md`. The underlying base project is documented in `BaseNotes.md`. The original archive membership condition discussed there has been superseded by the repaired callback.

## Earlier release checks

The new layer was rebuilt from source against the existing compiled base. All 43 module source signatures matched and the full schedule was identical. The demo passed again. The six-worker calibration on the reference host took 98.2 seconds. This is an installation and throughput check for the benchmark host. See `sprint/results/rush/` for the rebuild and calibration logs.
