# Fast search equivalence

The entry point is `ProbeEquivalence`. In namespace `Chess.Generator.Scan` it proves three independent decision equalities.

* `restart_decision` equates the found bit of the actual optimized restart with the indexed reference, for any index function and either depth. The hypotheses concern only distances and static row fields.
* `verify_equivalent` equates the complete verification booleans on any row whose family of alternatives passes the static loader checks.
* `accelerated_equivalent` equates the two closed full scans under the distance and loader checks. The result holds regardless of whether a search succeeds.

`ProbeMinimum` also supplies `fast_minimum`. It concludes `LeastStalemate 19` from two closed Boolean computations, `Joint.checkTogether Physical.checkedRowTables Physical.checkedRowTables` and `accelerated`. This proof does not depend on running any external search. Evaluating the full Boolean conditions is a separate certificate task.

## Proof structure

1. `ProbeGate` and `ProbeFold` treat the actual cache together with the recursive worker. A hit gives a failed subtree by the proved representation of the physical bytes. A miss allows the smaller-rank induction. Eviction is permitted. The argument requires neither equality of cache slots nor identical hit counts.
2. `ProbePlain`, `ProbeLimit` and `ProbeSeries` account for the uncached traversal, accumulated node counts through the 1,500,000-node limit, alternative lists, both parity roots, and the cached restart. Exact visit counts are used wherever they affect interruption.
3. `ProbeImage` through `ProbeReach` connect live identities, piece kinds, turns, clocks, flags, en passant and payment bytes. The move induction starts at concrete initial boards. A pending castle with broken rights is handled by its rejection charge before looking up individual movement charges.
4. `ProbeDecision` through `ProbeDest` relate the terminal and pruning tests, group counts, mandatory squares and destination masks. The static loading obligation is checked per alternative, including fallback and promotion variants.
5. `ProbeEmit` and `ProbeMoves` prove the order of generated moves, with ascending bit scans, all four promotions and castles. `ProbeBind` and `ProbeTerminal` connect the filtered moves and the unfiltered stalemate test. `ProbeClose` assembles the local and recursive arguments.

The remaining imported modules in the invariant, value and step directories are part of the proof. The final axiom reports for both main theorems contain only `propext`, `Classical.choice` and `Quot.sound`. Compiling these reductions does not evaluate the closed full scan.
