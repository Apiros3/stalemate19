# Bitboard search correspondence

**Status**. Lean checks a conditional equivalence between the concrete recursive calls in the supplied `BitSearch.lean` and `Chess.Cpp.Indexed`. The recursive proof works for all depths. The remaining assumptions are local facts about single board positions and their immediate successors. In particular, the proofs do not assume that any two recursive searches returned the same answer. The local assumptions are substantial and have not all been discharged.

The source here targets the original bitboard implementation. An optimized implementation such as `Fast.lean` requires its own correspondence to that implementation. These modules do not assert that a C++ binary or a native execution is trusted.

## Proved

All theorems below are in the namespace `BitSearch.Correct`.

| Modules | Main results |
| --- | --- |
| BitNeed, BitLayout | `need_sum` rewrites the actual 16-slot loop into individual charges. `single_delta` proves an incremental update if all but one position and kind are stable, pending mode is unchanged and the required right is still present. Both lane masks and the king and rook substitutions agree with the model. |
| BitCosts, BitStart | `dNeed_eq` relates travel cost to the reference model given the byte layout and static prices, including captures, promotions and castling. The initial 16 identities and both White rights are checked directly. |
| BitCut, BitLayer, BitMove, BitVisit, BitGate | Direct reduction of the original function proves `go_zero` and `go_succ`. The expansion is exactly a short-circuit visit of an ordered list obtained by applying the actual move checks to the generated array. `gate_eq` exposes the guard and cache outcome before any recursive calls. |
| BitTraversal, BitSimulation | `simulate` proves the whole uncached traversal from `Local`, including status, visit counts, cutoffs and previous visit totals. Negative slack and travel rejection are derived directly. |
| BitCached, BitMemoDFS | `simulate_memo` proves transfer of results, counts and related cache contents through recursive descent and sibling visits, given `CachedLocal`. `member_depth` proves the depth update on every accepted move. |
| BitRun, BitCriterion | Correspondence for the actual 17-ply dual root, 18-ply first pass, and 18-ply cached replay. The wrapper handles lists of promotion alternatives, the remaining quota and fresh restarts. `restart_eq` identifies the answer and count with `Indexed.restart`. `files` applies it to the entire batch under the same local obligations on every record variant. |
| BitFileCheck | `rates_of_checks` reduces the static price hypotheses to finite grid and row tests. `initial_state` supplies the initial node fields given the header. `minimum` connects the conditional equivalence to the existing generation and audit criteria. |

## Remaining proof obligations

1. Construct a relation on frames and reference nodes for the reachable states. It must hold for the initial calls and satisfy `State`, including identity bytes, pending rights, clocks and dynamic budgets. Extend the basic relations with the board occupancy, king, castling, target, potential and en passant facts needed below.
2. Supply `Rates` on each concrete variant. Prove or run the corresponding grid and price checks with proof evidence. The checker lemmas alone supply no checks on external data. Relate the row loader to its actual inputs.
3. Prove `Local.later` and the corresponding `CachedLocal.later` on nodes surviving the early travel tests. `Fits` specifies the terminal, rejection or branching case, including the extra and spare budgets. In the last case the lists of immediate child frames and reference moves must agree in order via `Paired`. This entails correct move generation, attack tests, masks, promotions, capture and castling effects, and the ledger and potential updates. A fact about all complete-game outcomes cannot replace this local step.
4. For the cached path, relate the physical arrays to `MemoDFS.Table` initially and after a probe. Establish the hit and miss cases and the relation after insertion. The exact-count statement uses the same slot policy, so differences in collision handling matter. The separate cache equality work can contribute to these obligations.
5. For a shortest-stalemate certificate, concrete coverage and successful numerical audit and search checks on both files remain necessary as well.

## Recheck

Build the main Lean modules and `BitGeometry`, `BitBoard`, `BitSearch` with Lean 4.19.0. Put their compiled import directories on LEAN_PATH as absolute paths. Run `bash recheck.sh` from this directory. The script writes the new modules into `rechecked`. It uses one worker and treats warnings as errors. The supplied log records the printed axiom dependencies.
