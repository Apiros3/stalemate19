# Bitboard representation lemmas

## Loading a candidate

`BitSearch.Fast.rowMask_setup` in `SetupRow.lean` holds for any geometry and input array. Induction over the 16 original White identities proves that the loader appends each decoded target and piece kind and sets exactly the bits of the missing targets. The resulting mask is below 2¹⁶.

`BitSearch.Fast.Load.pop_exact` in `SetupSWAR.lean` proves that the actual 64-bit population count equals the number of set bits among these 16 positions. The kernel checks the three counting stages for 256 possible byte values. Arithmetic on the two bytes then proves that the masked shifts preserve the separate counts and that multiplication modulo 2⁶⁴ followed by the final shift extracts their sum. `ScanFast.lean` uses this result in its header proof.

`SetupCharge.lean` proves the address and value at each of the 1,024 entries in the loader's price array. The proof follows the nested loops, with an invariant for the prefix already written. A promotion price minimizes the sum of the pawn distance to the promotion square and the promoted piece's distance onward over all eight promotion squares, starting at 99.

`SetupRates.lean` reduces agreement with the indexed target rates to a common geometry check and simple bounds on the target codes. `Chess.Generator.Scan.variant_rates` in `ScanRates.lean` proves the bounds from a printed row and membership in its list of alternatives, including the queen retry. Thus the only extra price hypothesis for those rows is `BitSearch.Fast.Load.boardPrices g = true`. It checks the ordinary distances and their byte representations for every piece kind and ordered square pair, plus the four promotion prices. `CheckGeometry.lean` evaluated this test to true on `BitSearch.geometry`. This evaluation supplies numerical evidence only. The equality remains a premise in the theorem.

## Applying a move

`MakeParts` and `MakeObserve` expand the concrete `Board.make` edits and track which fields of the 144-byte array they can change. `MakeShape` records the required index bounds and move restrictions. `MakeDelta` gives the following consequences under these hypotheses.

- `WhiteShape.slide` proves the change of White location and the unchanged fields required by the mask update for a non-castling White move.
- `BlackShape.others` and `BlackShape.dead` prove that a Black move preserves the other White pieces and marks the captured White identity, if any, with location 64. This includes the extra Black rook edit on castling.
- `unbroken` proves that a castling requirement satisfied after a move was already satisfied before it. Clearing rights cannot restore a missing right.

These are local representation results. They do not establish the shape conditions for every generated move or the entire recursive agreement with the indexed solver. The separate search theorems specify their remaining assumptions.
