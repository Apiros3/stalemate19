# Verifying the 19-ply minimum

Use Linux x86-64 with [Lean 4.19.0](../lean-toolchain), its native compiler (`leanc`), Python 3.10 or later, Bash and GNU Coreutils. On Windows, use WSL2 and clone into the Linux home directory. Run the commands below from the repository root.

## Full verification

```bash
sha256sum --quiet -c SHA256SUMS
JOBS=6 ./verify bootstrap
JOBS=10 ./verify full
./verify check
```

Run each step after the preceding one succeeds. Alternatively, `JOBS=6 ./verify all` uses six workers throughout. Reduce `JOBS` if memory is limited.

The [recorded run](../evidence/2026-12-24/full.log) used an Intel Core Ultra 7 265U under WSL2.

| Stage | Workers | Elapsed time |
| --- | ---: | ---: |
| Build, audit and replay | 6 | 43 min 10 s |
| Search and certificate assembly | 10 | 5 h 17 min 18 s |
| Final check | | 7 s |
| **Total** | | **6 h 00 min 35 s** |

The [final check](../tools/CheckResult.lean) validates the theorem's type and axiom dependencies after the runner checks every checkpoint. Look for these lines in the [output](../evidence/2026-12-24/CheckResult.log).

```text
SprintForest.checked : Chess.LeastStalemate 19
'SprintForest.checked' depends on axioms: [propext, Lean.ofReduceBool, Quot.sound]
```

## Monitoring and resuming

Run `watch -n 5 ./verify progress` in a second terminal. Each packet covers a different part of the search, so the percentage of completed tasks can differ from the fraction of elapsed time.

Repeat `./verify full` after an interrupted search, then run `./verify check`. The runner validates saved inputs and outputs before reuse. Keep the generated files under `.build/` together. If you change proof sources, inputs or the compiler, restart at bootstrap. The build generates `.build/full/SprintForest.lean` locally and never imports the recorded evidence.

## Command reference

| Command | Effect |
| --- | --- |
| `./verify build` | Compile the handwritten Lean modules, link native checkers and audit theorem assumptions. |
| `./verify audit` | Check the transitive axiom dependencies of the handwritten development. |
| `./verify smoke` | Build, replay three rows from each window, transfer them and check a small subtree with and without the cache. |
| `./verify bootstrap` | Build, then verify all 29,825 and 189,870 input rows and prove transfer to the reference search. |
| `./verify plan` | Write the full schedule and generated Lean sources after building the planner. |
| `./verify full` | Build or resume the scheduled proof after bootstrap. |
| `./verify progress` | Estimate progress by counting local checkpoints in the current schedule. |
| `./verify check` | Validate every checkpoint, import the generated root and check its type and axioms. |

The [CI workflow](../.github/workflows/check.yml) checks the distribution manifest, module graph, scripts and generator tests. The exhaustive search runs locally.

## Reading the code

| Start here | What it contains |
| --- | --- |
| [Stalemate.lean](../Stalemate.lean) | Public import with the minimum statement and finite decision procedures. |
| [Chess](../Stalemate/Chess/) and [Bounds](../Stalemate/Bounds/) | The model, witness, symmetry, opening and move-count bounds. |
| [Generation](../Stalemate/Generation/) | Exhaustive construction of candidate positions and justified filters. |
| [Search](../Stalemate/Search/) | Reference recursion, victim costs, pruning and memoization. |
| [Bitboard](../Stalemate/Bitboard/) | Efficient representation, execution and equivalence proofs. |
| [Constructive](../Stalemate/Constructive/) | Finite proofs about lists, arrays, bits and ranges. |
| [Certificate](../Stalemate/Certificate/) | Replay, cache correctness, transfer and [assembly](../Stalemate/Certificate/Assembly.lean). |
| [Data](../data/) and [tools](../tools/) | The two row files, scheduling weights, compiler driver and proof generators. |

For editor use, `lake build Stalemate` provides the public import. Lake uses its own `.lake/` cache. For the certificate use `./verify`. When editing sources, run `python3 tools/test_tools.py` and update the distribution hashes with `python3 tools/manifest.py --write`.
