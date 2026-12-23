# Why a genuine play survives the matching test

The two entry points are `Chess.Post.payments` in `PayResolve.lean` and `Chess.Post.Match.Scan.test_passes` in `ScanMatch.lean`. They apply to a normalized legal trace of length at least two and at most `n`, with `n = 17` or `n = 18`, given the preceding `ReadyRow` proof. The latter theorem concludes that the executable matching test returns true for the recorded row and the budgets from that trace.

## Identifying the victims

At each occupied Black square, keep the White origin taken on the piece's latest arrival if that endpoint has positive move cost. Store no claim for a quiet arrival or a zero-cost endpoint. A castling rook's new square has zero cost. `PayShape` proves the route restrictions, including those imposed by pawn file displacement and the first Black action. `PayMark` proves by induction that all claims are eligible, distinct and absent from the living White pieces. A new claim refers to a White piece alive immediately before the move, so it cannot duplicate a retained claim.

`PayLink` bounds the cost of each such origin by its actual recorded White moves. The proof follows the White piece through the verified travel graph, including the castling reference for a rook. The stationary obstacles are valid throughout the trace. A missing origin cannot be one of these obstacles, so removing its own square from the obstacle mask preserves its distance. For en passant, the proof uses the previous double step to bound the price at the capturing pawn's destination, which differs from the victim's square. Pawn-origin prices include the six-move cap.

## Bounding all claims at once

Write A for an endpoint's victim cost, Q for its quiet cost, and Z for the indicator of ranks 3 through 6. For a White label, P counts paid moves and G counts gifts. `PayStock` sums four contributions over the occupied squares.

| Balance | White contribution | Black contribution | Maximum increase on White turn | Maximum increase on Black turn |
|---|---|---|---|---|
| Victims | P | A | 1 | 0 |
| Quiet | −1 | Q | 0 | 1 |
| Regular quiet | −1 | 0 if eligible as opener, Q otherwise | 0 | 0 on first action, 1 thereafter |
| Combined | P + G − 1 | max(Z, A + Q) | 1 | 1 |

The combined balance reserves enough for a later gift when White captures a Black piece on one of the specified ranks. The ordinary stock-change identity accounts for the moving piece, any victim, and the rook on castling. This makes the bounds valid through captures of previously charged pieces.

`Chess.Post.Match.Proof.summation` in `PayTrace.lean` gives final upper bounds of n − 9, −7, −8 and n − 16 respectively. `PayResolve` subtracts the surviving White contributions using the placement and detour bounds. With W and H the sums of A and Q, w the free White budget, z the available quiet budget and d the field at offset 20, the resulting schedule satisfies

- W ≤ w and H ≤ z.
- W + H + d ≤ w + z.
- H < z unless a surviving endpoint is eligible for Black's first action.

The preceding `receipts` theorem adds the independent Black move bound.

## Finite matching

`ScanMatchJobs` requires every admitted endpoint to be on the board. `on_board` in `ScanMatch.lean` derives this from the living pieces in a receipt. This step matters because validity in the abstract table alone need not give a finite domain for every escape attack.

`ScanMatchOffers` enumerates on-board locations, original and promoted piece tags, and no victim or a missing White origin. One breadth-first search table supplies the victim prices. `ScanMatchLists` proves that every listed witness survives the preliminary budget filters and that precomputing covered requests preserves the residual problem. `ScanMatchGo` selects a mandatory request first, then prefers shorter lists. The proof works for every choice of outstanding request. Each accepted offer removes at least the selected request, so the initial number of requests suffices as recursion fuel.

The guarantee is one-way. Rejecting a row with this test excludes every trace satisfying the hypotheses. The proof does not require the Boolean test to accept exactly the same rows as a C++ run with an early return on step overflow. `CheckMatching.lean` contains six optional evaluations, distinct from the general theorem.
