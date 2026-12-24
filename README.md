# Stalemate in 19 plies

**The shortest possible stalemate in chess occurs on White’s tenth move.** From the standard starting position, that takes 19 plies, one ply for each move by either player.

This repository contains a Lean 4 proof of the minimum under the [formalized chess rules](Stalemate/Chess/Rules.lean).

```lean
SprintForest.checked : Chess.LeastStalemate 19
```

## A game that reaches the minimum

```text
1. e3   a5    2. Qh5   Ra6   3. Qxa5  h5
4. Qxc7 Rah6  5. h4    f6    6. Qxd7+ Kf7
7. Qxb7 Qd3   8. Qxb8  Qh7   9. Qxc8  Kg6
10. Qe6
```

After **10. Qe6**, Black’s pawn on f6 shields the king on g6 from the white queen. Moving the pawn would expose the king to check. Black’s pieces occupy five neighbouring squares. White’s queen covers f5 and f7, and the pawn on h4 covers g5. With no legal move and the king out of check, Black is stalemated.

Lean checks [the complete game](Stalemate/Chess/Loyd.lean) directly by kernel reduction.

## Why no shorter game works

The key observation is that four moves can return the board to its starting position. Play **1. Nf3 Nf6 2. Ng1 Ng8** before any shorter game. Repeating this sequence would turn any stalemate in fewer than 19 plies into one at 15, 16, 17 or 18 plies.

The proof groups those four lengths into two exhaustive searches. Lean checks that the search covers every candidate, that each pruning rule preserves possible solutions, and that neither search finds a stalemate.

[Read the proof guide](docs/proof.md) · [Inspect the final proof](evidence/2026-12-24/SprintForest.lean) · [View the verification log](evidence/2026-12-24/CheckResult.log)

## Verify the result

On Linux x86-64 or WSL2, install [Lean 4.19.0](lean-toolchain) with its native compiler, Python 3.10 or later, Bash and GNU Coreutils. Run these commands from the repository root.

```bash
sha256sum --quiet -c SHA256SUMS
JOBS=6 ./verify all
```

For a smaller test, run `./verify smoke`. The [full verification](docs/verification.md) took about six hours on an Intel Core Ultra 7 265U using six workers for setup and ten for the search. The guide covers configuration, progress, resumption and the source layout.

## Proof dependencies

The [audit of the handwritten proofs](evidence/2026-12-24/Audit.log) reports `propext` and `Quot.sound`. The [final theorem](evidence/2026-12-24/SprintForest.log) also uses `Lean.ofReduceBool` for native computation. This places the Lean compiler, linked native code, toolchain and runtime in the trusted base alongside the kernel.
