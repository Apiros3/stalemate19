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
- [Full run log](sprint/results/rush/full-2026-12-23/full.log)

**Trust assumptions.** Lean reports `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. The search uses `native_decide`, so the result relies on the Lean compiler, linked native code, native toolchain and runtime as well as the kernel. The commands below regenerate the proof objects from source.

## Reproduce the result

Use a fresh checkout on Linux x86-64 with Lean **4.19.0**, its native compiler (`leanc`), Python 3.10 or newer, Bash and GNU Coreutils. Under WSL2, clone into the Linux home directory. Run from the repository root.

```bash
sha256sum --quiet -c SHA256SUMS
JOBS=6 bash sprint/run_rush.sh bootstrap
JOBS=10 bash sprint/run_rush.sh full
bash sprint/run_rush.sh check
```

1. **Bootstrap** compiles the proof libraries, verifies the input rows and builds the native checker. The run on 23 December took about an hour for setup.
2. **Full** generates the schedule, checks each packet, and joins the results. On an Intel Core Ultra 7 265U under WSL2, this stage took 5 h 38 min by the clock. The runner reported 18,557 seconds (5 h 09 min). The log does not explain the difference. Lower `JOBS` if memory is limited.
3. **Check** imports the completed proof and checks its type and axiom dependencies. Look for `SprintForest.checked : Chess.LeastStalemate 19`. GitHub Actions checks file integrity and script syntax only.

### Progress and resumption

Run `watch -n 5 python3 sprint/progress.py` in another terminal to see checkpoint counts. Task durations vary. To resume an interrupted search, repeat the **full** command in the same checkout. The runner checks the toolchain, compiled dependencies, generated sources and saved output hashes before reusing tasks. Keep the original build if you change proof inputs or source files. Start a fresh checkout for the changed proof.

To inspect the schedule after bootstrap without running the search, use `bash sprint/run_rush.sh plan`. Generated sources, logs and compiled proofs stay in `sprint/runs/rush-full/`. The [recorded results](sprint/results/rush/full-2026-12-23/) document the original run.

## How the proof fits together

- [Chess rules](StalemateVerification/Lean/Chess.lean) define legal play and stalemate. [Search](StalemateVerification/Lean/Search.lean) relates the minimum to the absence of shorter games.
- The [two input files](scale/inputs/) contain 29,825 rows for the 17-ply window and 189,870 for the 18-ply window. [Replay](scale/certify.py) checks them in blocks. [Loader checks](value/certTables.py) and [transfer](scale/finalize.py) connect the results to the reference search.
- [Candidate generation](Formal/Generator/) and [Rush equivalence](sprint/rush/RushEq.lean) justify the optimized search. [Cache correctness](estimate/Repair.lean) covers missing rows by running the reference verifier on each miss.
- [Assembly](sprint/runner/RushAssembly.lean) proves how the checked ranges combine. The [runner](sprint/runner/forest.py) generates the Lean files for each packet and join, ending with `SprintForest.lean`.
