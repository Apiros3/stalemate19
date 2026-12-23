# Candidate filters following plans.cpp

Lean 4.19.0 checks the 16 Filter modules with warnings as errors. They extend SurvivorPaths and use DeathWeighted, DeathOpener and DeathChecked. The entry point is `Chess.Post.minimum` in FilterFiles.lean. It is **conditional** on `Files` for each of the 17- and 18-ply searches.

## Verified implications

* FilterPeople, FilterGroups, FilterOrder, FilterRoute and FilterPass show how real defenders yield cover choices. They handle the shared promotion identity, shared pin and block tasks, extra defenders, dominance, group minima and arbitrary group sorting. `passes` quantifies over all groups satisfying `Build`.
* FilterHome, FilterLedger, FilterBound, FilterCredit, FilterZero, FilterOpen and FilterWeighted derive the discounted budgets and opening reserves along the play. `four` covers both strong calls, light and capture under local price conditions.
* FilterMatch, FilterGo and FilterForbidden justify the forbidden mask, real coverage of the requests, and the dynamic price, identity, square, quiet and opening tests. Given a payment schedule, `Match.assign` in FilterFiles proves existence of a successful branch for every task ordering, without needing the 50,000-step retention exit.
* `accepted` combines these implications. `Pipeline.retains` feeds the resulting row membership into the interface used by `Victim.minimum_of_files`.

## Remaining obligations

1. `Pipeline.details` requires concrete tables. Establish `Static` and `Capture` for the distance and price computations, including initialization, legal moves, promotion, castling, cheap and prepaid lower bounds, and opening constants. The all-origin quantifiers in the rook and capture inequalities may require extending costs to unused entries or refining the hypotheses to reachable labels.
2. The same premise requires the matching input, forbidden mask, request list and drop count to agree with the row. Instantiate `Table.admissible` with the actual static movement flags, prices and victim links. Construct `Match.Receipts` from a play, assigning each survivor a zero, quiet or unique victim payment and proving the aggregate bounds in `Funds`, including the opening reserve.
3. `Pipeline.saved` requires every eligible accepted row to be in the given archive. This includes exhaustive generation, raw group and extra enumeration, lower bounds for the prepared groups, matching list construction and agreement with the concrete filters. The Lean relations do not establish equivalence to a compiled C++ binary.
4. `Files.prices` and `Files.negative` require the numerical victim audits and the negative recursive search results for both actual archives. These modules do not discharge those computations.
