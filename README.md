# Stalemate in 19 plies

From the standard chess starting position, the shortest game ending in stalemate takes **19 plies**. White makes the tenth move. The theorem concerns the [move and stalemate rules](Stalemate/Chess/Rules.lean) encoded in this repository.

```lean
SprintForest.checked : Chess.LeastStalemate 19
```

The [witness game](Stalemate/Chess/Loyd.lean) supplies the upper bound. The lower bound excludes every shorter history by combining mathematical reductions with a finite search. Read the [proof guide](docs/proof.md) for the game, the reduction to two search budgets and the argument that pruning preserves possible solutions.

**Verification status.** The [recorded run](evidence/2026-12-23/) passed on 23 December 2026, before the module reorganization and proof changes. It checked 1,742 packets and 580 joins across 19 batches. The [independent import](evidence/2026-12-23/CheckResult.lean) and [axiom report](evidence/2026-12-23/CheckResult.log) refer to that run. Regenerate the certificate for this source tree before reporting a new full verification.

## Reproduce the result

Use Linux x86-64 or WSL2 with [Lean 4.19.0](lean-toolchain), `leanc`, Python 3.10 or later, Bash and GNU Coreutils. No Mathlib or C++ search executable is required. In WSL2, keep the checkout on the Linux filesystem. Run these commands from the repository root.

```bash
sha256sum --quiet -c SHA256SUMS
JOBS=6 ./verify bootstrap
JOBS=10 ./verify full
./verify check
```

Or use `JOBS=6 ./verify all` for the three verification stages together. Reduce `JOBS` on memory-constrained machines. A previous run on an Intel Core Ultra 7 265U under WSL2 took about an hour for setup and 5 h 38 min by the clock for the full search. The [runner log](evidence/2026-12-23/full.log) reports 18,557 seconds for the search. The reason for the difference is unknown. These timings are historical.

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

Repeat `./verify full` after an interruption. Run `watch -n 5 ./verify progress` in another terminal to monitor a run. The number of tasks remaining is a poor predictor of elapsed time. Avoid running bootstrap concurrently with full verification. After changing proof sources, inputs or compiler, start again at bootstrap. The build checks input and output hashes before reuse. Use a fresh source directory for this layout. Old compiled objects are incompatible.

The generated proof ends at `.build/full/SprintForest.lean`. The [final check](tools/CheckResult.lean) must report the theorem shown above. All generated files live under `.build/`. The archived evidence is never imported by the build. The [CI workflow](.github/workflows/check.yml) checks distribution integrity, imports, script syntax and generator tests. It does not run the exhaustive search.

## Reading the code

| Start here | What it contains |
| --- | --- |
| [Stalemate.lean](Stalemate.lean) | Public import with the minimum statement and finite decision procedures. |
| [Chess](Stalemate/Chess/) and [Bounds](Stalemate/Bounds/) | The model, witness, symmetry, opening and move-count bounds. |
| [Generation](Stalemate/Generation/) | Exhaustive construction of candidate positions and justified filters. |
| [Search](Stalemate/Search/) | Reference recursion, victim costs, pruning and memoization. |
| [Bitboard](Stalemate/Bitboard/) | Efficient representation, execution and equivalence proofs. |
| [Constructive](Stalemate/Constructive/) | Finite proofs about lists, arrays, bits and ranges. |
| [Certificate](Stalemate/Certificate/) | Replay, cache correctness, transfer and [assembly](Stalemate/Certificate/Assembly.lean). |
| [Data](data/) and [tools](tools/) | The two row files, scheduling weights, compiler driver and proof generators. |

For editor use, `lake build Stalemate` provides the public import. Lake uses its own `.lake/` cache. For the certificate use `./verify`. When editing sources, run `python3 tools/test_tools.py` and update the distribution hashes with `python3 tools/manifest.py --write`.

## Constructivity and trust

The [witness](Stalemate/Chess/Loyd.lean) uses no axioms. The [audit](tools/Audit.lean) checks all safe declarations in the handwritten mathematical modules, including private lemmas, decision procedures, search correctness and certificate assembly. It permits only `propext` and `Quot.sound`. The tactic implementation runs at elaboration time. The kernel checks the proof terms it produces.

The [replay](tools/CheckReplay.lean), [sample](tools/CheckSample.lean) and [final check](tools/CheckResult.lean) additionally permit `Lean.ofReduceBool` for `native_decide`. All reject `Classical.choice`. Native evaluation adds the compiler, linked code, native toolchain and runtime to the trusted base. The [proof guide](docs/proof.md#constructive-parts-of-the-proof) explains the finite decisions and distinguishes the archived run from this revision.
