# Cache and local optimization proofs

These modules use Lean 4.19.0 and the original bitboard definitions. The conclusions about the cache concern the decision to reject a branch. Different collision patterns can change visit counts.

## Cache

* `BitMemo.lean` proves `same_iff` for the actual byte loop and `access_eq` for `BitSearch.visit`. The loop compares exactly the 80 bytes in positions 64 through 143. `Stored.hit` shows a hit leaves the count and table intact and gives a previously stored frame with matching flags and bytes. A direct replacement on a miss preserves the invariant. `Same.digits` recovers the field values under their bit bounds. The en passant sentinel 64 and square 0 both encode as 0. The proof uses the existing valid-square restriction to rule out square 0 as a real en passant target.
* `BitMemoSound.lean` connects the 32 position bytes, the White counters and the pawn type bytes to `Chess.Cpp.MemoDFS.packed`. On an eligible White-turn node, `Encodes.flags_eq` recovers the generation-zero flag word of the model. `Same.key` and `Same.answer` then give equal model keys, equal remaining ranks and equal search decisions. `no_false_hit` proves a hit forces failure if the table is safe at the current rank. No collision-freedom assumption is used.
* `BitMemoRender.lean` supplies a concrete cache image for any recorded model node satisfying the ready guard. The unused occupant bytes and masks are placeholders in this representation. It is used only by the cache operation.
* `CacheTransfer.lean` proves `runDFS_correct` by induction over the verified model's traversal, substituting the actual bitboard visit operation for the model's table probe. An active ancestor has greater remaining rank, so its entry need not yet certify failure. A completed failed subtree preserves earlier safety guarantees. `cached_initial` instantiates the concrete image without a selector hypothesis for both initial turn arrangements, clocks below 16 and a retained White king. The decision agrees with `Chess.Cpp.search`.

The last proof uses the existing model's move generation, node inspection and ledger updates. Applying the same proof to the optimized traversal still needs preservation of the physical board representation by all streamed transitions and agreement on move generation, guards and traversal. This proof does not certify the numerical candidate archive.

## Optimization lemmas

* `FastBoardProof.lean` proves that `Fast.quiet` and `Fast.make` yield the original board given the piece's stored kind and source. `Fast.inCheck` agrees with `Board.check` for arbitrary boards, geometries and sides.
* `FastGroupProof.lean` proves the reverse scan in `Fast.inspect` agrees with the forward group loop extracted from the original `BitSearch.go`. The proof handles arbitrary occupied options and arbitrary group arrays. Group updates commute. `blackMask_eq` proves the combined destination mask equals the three original successive tests.
* `MaskLimit.lean` proves an n-bit word clears after n calls to `eraseLow`. The n = 16 case covers missing White identities whenever the mask fits in 16 bits.
* `FastDiscard.lean` proves the additional source and destination exclusions imply the original move routine `BitSearch.Correct.choose` returns its skip value. It uses precise local conditions on target tags, source and capture IDs, White occupancy and the victim mask. Preservation of those conditions remains a separate obligation.

The log `memo-check.log` gives the compilation order and axiom reports. `BitSearch`, `MemoWire`, `Fast` and `BitMove` and their imports must be available on LEAN_PATH. Each file was checked with `lean -j1 -s 65536 -DwarningAsError=true`.
