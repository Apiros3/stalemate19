# Mathematical argument and trust boundary

The result with the fewest prerequisites is in Generator/ScanCertificate.lean. In namespace `Chess.Generator.Scan` it has type

```lean
theorem minimum (h : certificate = true) : LeastStalemate 19
```

The program `certificate` is closed. It takes no archive, C++ executable, theorem about an external run, or user-supplied mathematical hypothesis. The theorem still requires a proof of the displayed equality. A successful build checks the implication only.

## 1. Reduction to two windows

In StalemateVerification/Lean, Chess.lean defines `possibleAt n` by legal play from the initial position. The final player must have no legal move and must be out of check. Search.lean defines `LeastStalemate n` as existence at n and the lower bound n on every possible length. Loyd.lean checks an explicit 19-ply game with kernel reduction. The theorem `window_normalized` in Window.lean reduces the remaining exclusions to lengths 15, 16, 17 and 18. The two odd lengths are reflected so the player who is stuck is always White. The odd window starts with Black and the even window starts with White.

Suppose there is a counterexample. The lemma `candidate_of_play` constructs its labeled trace, castling choice, terminal requirements, initial guards and ready candidate. The proof in DeathChecked.lean uses this construction to show that exhaustive retention, audited prices and a negative search for every retained row exclude the entire window. Those three requirements determine the rest of the argument.

## 2. Why a genuine candidate is generated

The definition `generatedRows` constructs candidates from 19 pawn budget and pricing choices. The proof only needs inclusion of the relevant candidates. Duplicates are safe.

* ScanStart, ScanPieces, ScanEnd, ScanPlan and ScanFees prove that the real trace has a path through the pawn slots, king and castling choices, stationary pieces and recursive placement of remaining pieces. Every placement removes an active origin, so the recursion bound covers this path. The end checks include pin subsets, blocked squares, promotion alternatives and detour charges. `emits` identifies the proposed record, including both square masks and the correction for the window.
* ScanPlain and ScanSolve establish executability of the ordinary cover test. Each extra offer removes at least the selected escape square. Covering the mandatory jobs first and using the count of remaining squares as the subsequent recursion bound therefore preserves any successful cover.
* Capture/CapPipeline derives the capture cost metric from the emitted row. The proof covers stationary obstacles, admissible travel edges and the promotion alias. The fast price calculation and the four weighted cover filters are connected in Capture/WeightedTests. All are necessary conditions on a real play.
* Match/PayResolve constructs a schedule with separate victims and proves the White move and Black quiet move budgets. Match/ScanMatch proves that a real receipt refers to on-board locations. This justifies enumerating only the 64 squares. Its `test_passes` theorem transfers the schedule to the executable matching test. See Match/Matching.md for the accounting argument.
* Generator/ScanRows combines the capture and payment proofs in `remaining`. It uses `Guard.accepted` and the executable filter lemmas to prove `exhaustive_both` without any archive or numerical assumptions.

The purpose of the inclusion proof is to prevent false negatives. It does not assert that all proposed rows are reachable. It also leaves open whether the particular C++ files contain everything this Lean generator emits. For example, the C++ matching test can keep a row when a work limit expires. The Lean test runs the bounded matching recursion to completion.

## 3. Why a real play cannot be pruned by the checked search

ScanPotential computes proposed dual values using reverse travel distances and a rectangular Hungarian assignment. No optimality theorem about the producer is needed. The proof checks the resulting local inequalities and charges with `Victim.Exec` on every applicable promotion alternative. A candidate whose reserve alone exceeds its budget uses the existing proved reserve cut. A failed mandatory audit prevents the certificate from succeeding.

For each row the second condition in `verify` is a negative result from `Indexed.restart`. This is the earlier verified recursive solver with full key comparisons on cache hits, an interrupted pass and a memoized restart. The slot hash affects the cache location only. The restart equality and promotion handling connect its answer to the modeled recursive search. In DeathChecked.lean, `hit` turns a ready trace and audited prices into a positive result on its row. That contradicts a negative result for every retained row. Applying `minimum_of_files` to both windows finishes the implication.

## 4. Discharging the computation in parts

ScanStream proves equivalence of the streaming traversal to the universal test of the lists. SeedGate and SeedSparse prove that checking shared conditions early preserves all callbacks. ScanCombined proves that one traversal can run both window checks, with the respective budgets preserved.

ScanSplit allows variable subdivision down to any pawn prefix. `Split.good` returns false for invalid paths. `Split.gather` requires every index in the actual finite list of children. `Split.complete` requires every batch index. Thus results for all pieces can be combined without trusting a scheduler's claim of completeness. A check of a single piece says nothing about its siblings.

A second option, `from_archive`, checks containment of all generated rows and then checks the archived rows. A third option, `accelerated_minimum`, uses the bitboard search. The extra hypotheses on that route concern the board invariant and the simulation of the indexed model. See Bitboard/FastProof.md and Setup/Representation.md. The first two options do not depend on those hypotheses.

## 5. Kernel reduction of individual cases

The identity `Structural.identical` in Generator/ScanStructural.lean follows from `Indexed.decision`, `Indexed.evaluate_eq` and `Joint.joint_eq`. It allows the kernel to use direct structural recursion in place of the cutoff and restart while leaving the Boolean answer unchanged. `Structural.test_eq` gives the same result for any batch and path. This substitution preserves search decisions. It need not preserve running times or visit counts.

Tests/KernelDFS.lean illustrates the same equality for four concrete rows with explicit price arrays. The price arrays appear as input constants. These theorems cover exactly the negative search for the indicated data. Tests/NativeExamples.lean also checks membership and the numerical audit with Lean-generated proposals, using the separate native trust assumption.
