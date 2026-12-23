# Geometry, attacks and the resulting position

These 32 Lean modules extend the 19 modules described in BoardInvariant.md. The interface for the indexed model is in the namespace `BitSearch.Correct.Physical`.

## Main results

* `History.masks` reconstructs all six piece masks from the occupant and type bytes. It needs a history and the standard geometry. The induction starts on the actual initial board and preserves the masks under castling, captures, and promotion.
* `Palette.attackEq` compares the bitboard attack test on any square for either color against `Chess.attacked`. Its premises are the color and type bits on that board and membership of the target in the 64 squares. It uses the actual table constructor `BitSearch.geometry`.
* `Aligned.checkEq` compares `Board.check` with `Chess.inCheck` on an aligned history.
* `Aligned.afterCheck` proves that the check test after `Board.make` agrees with the attack on the mover's king in `Chess.after`. The proof allows any payment value. The premises are an aligned history, standard geometry, a provisional model move, and a bitboard move related to it by `Mirrors`. Provisional legality includes source, destination, ownership, landing, promotion, and the movement pattern. It omits the final king-safety test.
* `Aligned.rejectEq` consequently proves that the resulting check bit is the negation of `Chess.allowed` under those premises. Neither theorem assumes final legality or a valid post-move history.

The search comparison needs separate proofs that the two generators produce matching ordered moves, that the remaining ledger and pruning updates correspond, and that the alternative rows meet the setup requirements. The attack results do not certify the outcome of a search run.

## How the attack proof works

1. StrikeRows and StrikeTable project each of the nine movement and pawn capture tables through both loops of the actual table builder. The projection proves exactly which bits are set and proves that unused between entries are zero.
2. StrikeMath connects the computed file and rank differences to the model patterns. StrikeProof proves `betweenEq` for all triples of squares. It uses the ray formula already derived in GeoBetween on aligned pairs. The kernel checks that formula against `Chess.between` in eight batches of eight sources each. RayBase, Ray0 through Ray7, and StrikeRays implement those batches. Nonaligned and self pairs follow separately from the zero entries and the arithmetic definition.
3. StrikeScan proves the exact early exit behavior of the low-bit scan. StrikeLocal and StrikeAttack combine it with the color and type interpretation, reverse the attack direction, and test for blockers. StrikeKing identifies the royal square from the model labels.
4. StrikeRender, StrikeMatch, and StrikeAfter interpret the occupant and type fields following the move. In particular, they handle removal of the en passant victim on a separate square and the additional rook motion in castling. StrikePost applies the same attack theorem to that new board.

## Other interfaces

IdentityPop and IdentityCount derive the population count for any 64-bit word. IdentityOwed proves the owed-piece formula given the home-mask count. IdentityEP, IdentityBits, and IdentityFlags prove the en passant and castling-right updates for matched legal moves. These last updates apply once the king-safety test has been passed.

## Rebuild

Run `check_attacks.sh` with Lean 4.19.0 in PATH and absolute LEAN_PATH entries for the base project, the compiled invariant modules, and the simulation dependencies through ProbeMatch, ProbePath, and ProbePre. The script places the 32 new compiled files in a temporary directory and checks warnings as errors. Each batch uses a fresh Lean process to bound memory consumption. The proofs use kernel reduction and the standard axioms propext, Classical.choice, and Quot.sound.
