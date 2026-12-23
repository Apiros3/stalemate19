# Correspondence of the optimized bitboard search

The main result is `BitSearch.Fast.go_eq` in `BoardInvariant.lean`. It proves equality of the actual recursive calls with every component of the returned accumulator, including status, visited count and cache table. Its inputs include a live accumulator, a valid side, the 16-bit row mask and consistent board fields along the original one-move relation. The optimized call starts with its three annotations computed from the board. The induction proves that the updates passed to recursive calls give the same values as recomputation.

`FastArchive.lean` extends this result through both starting positions, interrupted passes, promotion alternatives, cached restarts, and the batch check. `LayoutStart.lean` checks the initial occupancy and identity properties by kernel reduction. In `GeometryRule.lean`, `setup_fields` shows that **one board invariant for the common geometry** suffices for all rows, without separate proofs about each row's updates. `minimum_setup` connects that sufficient condition to the previous conditional minimum theorem. The printed dependencies of these results are `propext`, `Classical.choice` and `Quot.sound`.

## What the proofs do

- The bit scan visits exactly the increasing list of set squares. The proof derives the subtraction and low-bit identities algebraically and checks the population count on the 64 possible low-bit prefixes. Streamed source and target selection preserves the order of all retained callbacks. A discarded callback is proved to leave the accumulator unchanged. This includes White's zero-spare filter, Black's retained-target filter and the castle cases.
- The guard computation is equal after reordering groups, checking reachability with 16 slots, altering the cache key expression, and delaying source and destination masks. The original count limit, early exits and terminal tests are preserved.
- The actual setup loop constructs the correct missing-identity mask. The board byte edits give the changed position and kind at a moving White identity, preserve the other White identities, and remove precisely the Black move's captured White identity. These facts prove the incremental cost, victim-square mask and forced-square mask formulas, including promotion and loss of a pending castling right.
- Induction on fuel, together with short-circuit list traversal, establishes the recursive equality. Reachability uses the original move filter with arbitrary spare and excess budgets. It does not use agreement of any complete searches.

## Open conditions

A proof of `GeometryRule g P` for the actual geometry is still required, or one can prove the narrower `Maintained` hypotheses directly. The former asks for an auxiliary invariant `P` on a board and side. It must hold at initialization, imply the indexed occupancy and king, en passant and castling facts in `Layout` given live targets, and be preserved by each issued move. It must also preserve the presence of any White identity that was not captured. The original filter already rejects Black captures of retained White identities. These conditions concern individual board positions and edits. They are independent of row prices and recursion.

For the current bitboard interface see Generator/ScanBridge.lean. The simulation conditions are `Simulates 17` and `Simulates 18`. Candidate retention for the Lean generator is proved separately in ScanRows. The archive comparison and the full numerical certificate are distinct from this simulation.

## Modules in dependency order

The following table lists every new Lean module needed for this correspondence. The prior package and its verified extension modules are prerequisites.

| Part | Files |
| --- | --- |
| Word and stream | WordWalk.lean, ScanFold.lean, StreamFusion.lean, CastleFusion.lean |
| Node guards | GateChunk.lean, NewGate.lean |
| Annotations and move filter | MaskDescribe.lean, MaskDeltas.lean, StepRules.lean, StepTransfer.lean |
| Recursive correspondence | FieldInvariant.lean, CallbackEq.lean, FastRecursion.lean |
| Shared indexed board and loader | MakeShape.lean, MakeParts.lean, MakeObserve.lean, MakeDelta.lean, SetupRow.lean |
| Application | BoardInvariant.lean, FastArchive.lean, LayoutStart.lean, GeometryRule.lean |
