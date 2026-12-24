# Why the minimum is 19 plies

A ply is one move by one player. [`Chess.LeastStalemate 19`](../Stalemate/Chess/Minimum.lean) asserts both that a game of length 19 ends in stalemate and that every game ending in stalemate has length at least 19.

## A game attaining the bound

[The witness](../Stalemate/Chess/Loyd.lean) is an explicit list of moves. Lean checks `loyd_is_stalemate` by kernel reduction.

```text
1. e3   a5    2. Qh5   Ra6   3. Qxa5  h5
4. Qxc7 Rah6  5. h4    f6    6. Qxd7+ Kf7
7. Qxb7 Qd3   8. Qxb8  Qh7   9. Qxc8  Kg6
10. Qe6
```

[The move rules](../Stalemate/Chess/Rules.lean) track king safety, castling rights, en passant and promotion. After White's tenth move, Black is out of check and has no legal move. The theorem concerns this formal model. Repetition counts, draw claims and move clocks are omitted. Adding rules that stop games earlier can only restrict the histories considered for the lower bound.

## Why two searches cover all shorter games

The four plies `1. Nf3 Nf6 2. Ng1 Ng8` restore every field of the initial position. Prepending them repeatedly takes any hypothetical stalemate of length at most 18 to one of lengths 15, 16, 17 or 18. [`Chess.window`](../Stalemate/Chess/Padding.lean) proves this reduction. The separate [opening bound](../Stalemate/Bounds/Opening/TenPlies.lean) rules out lengths below 10 directly.

For odd lengths, [reflecting ranks and exchanging colours](../Stalemate/Chess/MirrorStart.lean) makes White the stalemated player. The [four resulting obligations](../Stalemate/Chess/Window.lean) fit into two searches because each [completeness theorem](../Stalemate/Search/Reference/SearchCorrect.lean) allows a game to finish before its budget runs out.

| Search budget | First player after normalization | Lengths covered | Maximum moves by White and Black |
| --- | --- | --- | --- |
| 17 plies | Black | 15 and 17 | 8 and 9 |
| 18 plies | White | 16 and 18 | 9 and 9 |

## Why pruning preserves a possible solution

Suppose a shorter game exists. Follow that game through the proof of [`CheckedFiles.excludes`](../Stalemate/Search/Victims/DeathChecked.lean).

1. **Generate a target.** Track each piece by its original square. A [23-integer row](../Stalemate/Search/Reference/SearchRows.lean) encodes the terminal positions of White's pieces, together with castling, pin, blocking and move-budget information. [`Scan.exhaustive`](../Stalemate/Generation/Scan/ScanRows.lean) proves that a row for the putative game survives the generator's filters.
2. **Justify the cost bounds.** For example, if three more White pieces must disappear, Black needs at least three remaining moves to capture them. The [search](../Stalemate/Search/Reference/SearchModel.lean) also bounds travel and the moves spent on pieces that will be captured. [Numerical checks](../Stalemate/Search/Victims/VictimAudit.lean) validate the proposed costs for the relevant alternatives, including promotions.
3. **Follow the moves.** [`solve_complete`](../Stalemate/Search/Reference/SearchCorrect.lean) uses induction on the remaining play. The bounds permit the next move of a feasible game, so search must return `found = true`. The [memoized restart](../Stalemate/Search/Memo/MemoRun.lean) preserves this answer even if the initial search exceeds its node limit.

The [reference verifier](../Stalemate/Generation/Scan/ScanCertificate.lean) requires the cost checks to pass and the search to return `found = false`. Its success on every generated row contradicts the hypothetical game.

## What the computation certifies

The [17-ply](../data/window17.txt) and [18-ply](../data/window18.txt) files supply 29,825 and 189,870 cached rows. [Bitboard equivalence](../Stalemate/Bitboard/Simulation/ProbeEquivalence.lean) and [transfer](../Stalemate/Certificate/Transfer/TicketTransfer.lean) justify reusing their results after checking the geometry and loaded tables. **The files need no completeness assumption.** On a miss, the [packet checker](../Stalemate/Certificate/Packet.lean) runs the reference verifier. [`test_eq`](../Stalemate/Certificate/VerifiedCache.lean) proves that this lookup gives the same answer as checking the row directly.

[Lean defines 19 batches](../Stalemate/Generation/CandidateCoverage.lean) by splitting the pawn enumeration. The number of batches is independent of the number of plies. [Scheduling weights](../data/batches.txt) influence how the work is divided. [`rangeJoin`](../Stalemate/Certificate/Replay/TicketRange.lean) combines adjacent ranges, and [`assemble`](../Stalemate/Certificate/Assembly.lean) requires coverage up to the generator's actual child count. At the root, `finish` turns coverage of all 19 batches into the minimum theorem.

## Trust and recorded evidence

The [24 December 2026 run](../evidence/2026-12-24/full.log) verified the constructive revision with Lean 4.19.0. It replayed 29,825 rows at 17 plies and 189,870 rows at 18 plies, then checked 1,742 packets and 580 joins. The [final check](../evidence/2026-12-24/CheckResult.log) validated every search checkpoint and imported `SprintForest.checked : Chess.LeastStalemate 19`.

The [audit](../evidence/2026-12-24/Audit.log) found only `propext` and `Quot.sound` in 18,496 safe declarations across 594 mathematical modules. The [final theorem](../evidence/2026-12-24/SprintForest.log) also depends on `Lean.ofReduceBool` for `native_decide`. This adds the compiler, native toolchain, linked code and runtime to the trusted base.

The [23 December axiom report](../evidence/2026-12-23/CheckResult.log) belongs to the previous implementation. It includes `Classical.choice`, which is absent from the constructive theorem's dependencies.

## Constructive parts of the proof

The named decisions in [Stalemate.lean](../Stalemate.lean) work for any fixed length. For existence, `start_iff` relates the Boolean reference search to a legal history. For minimality, `least_iff_range` restricts the universal bound to the finitely many smaller lengths. Neither decision invokes the generated certificate.

Several parts of the proof now use finite evidence directly.

- [Pin accounting](../Stalemate/Generation/Placement/PinSum.lean) constructs a selection function by induction over the finite list of tasks. It needs a witness only for members of that list.
- [Pawn and king constraints](../Stalemate/Generation/Endpoint/EndpointPawn.lean) decide friendly occupancy by inspecting a board entry. [Reverse moves](../Stalemate/Search/Captures/PeelProgress.lean) reduce quantification over retained pieces to 64 squares and six kinds.
- The [arithmetic tactic](../Stalemate/Tactic/ConstructiveOmega.lean) uses Lean's arithmetic solver and supplies decision instances for propositional steps in its proof term. The kernel checks the result. [The audit](../tools/Audit.lean) traverses actual proof dependencies to catch accidental use of classical instances or native evaluation.

A finite domain alone does not give a decision procedure for an arbitrary predicate. For example, a mask could assign the same unknown proposition to all 64 squares. [Counting](../Stalemate/Bounds/Ledger/Tally.lean) now requires a `DecidablePred` argument. Each [placement state](../Stalemate/Generation/Placement/PlacementGuards.lean) supplies procedures for its occupied, required, possible and capture masks. The proofs show that changing the procedure while preserving its predicate leaves the count unchanged.

[Pin coverage](../Stalemate/Generation/Cover/CoverGeometry.lean) restricts its existential tests to lists proved to contain every possible pin. The [option table](../Stalemate/Generation/Cover/CoverTable.lean) enumerates admissible options. The [archive](../Stalemate/Certificate/Archive.lean) uses a hash to select a bucket, then compares full rows. Its membership theorem covers collisions and duplicate rows. [Finite library lemmas](../Stalemate/Constructive/) handle list operations, bit arithmetic, arrays and ranges without importing a classical proof of the same result.

Run `./verify audit` after building to inspect dependencies. It checks all safe declarations in the mathematical modules, including private auxiliary results. Its only permitted axioms are `propext` and `Quot.sound`. The elaborator implementation is outside this set of declarations. Its output is part of the proofs being checked. Run `./verify smoke` to check the same subtree with both cache modes, including native decisions and replay transfer. The [final check](../tools/CheckResult.lean) requires the exact minimum theorem and allows only `propext`, `Quot.sound` and `Lean.ofReduceBool`. A successful sample does not establish complete coverage.
