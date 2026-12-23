# Victim costs in Lean

The main theorem is `Chess.Cpp.Victim.result_ok` in `DeathResult.lean`. For the normalized 17 or 18 ply window, it takes a legal labelled play (`Plans`), length bounds, the generator witness (`ThroughPlans`) and its emitted record (`Printed`). It proves that the calculated one-time charge fits the spare budget and the actual survivor surplus. The same calculation satisfies `Deaths.Writes` for every missing identity with the budget left after the actual survivors' moves.

| Modules | Result |
| --- | --- |
| DeathGrid, DeathColumns | `mask_for_missing` handles the castling king as an obstacle. `pawn_unblocked` justifies the pawn shortcut on reachable squares. `column_direct` covers zero budget and the six-move promotion relaxation. |
| DeathSweep, DeathResult | `sweep_visits` proves that the increasing submask loop reaches the true optional return mask. `prices_correct` combines the first successful budget with pointwise minima. `affordable` uses the survivor reverse scan and the actual play to supply a successful budget. |
| DeathView, DeathViewScan, DeathFromRow | `row_surface` proves reconstruction from a matching promotion alternative. The hidden payment history and Black pieces do not affect the calculation. |
| DeathWall, DeathLower | `wall_static` and `corridor_ok` justify the obstacles along that play. `result_pos` proves a cost of at least one beyond the two home ranks. |
| DeathMetric, DeathWeighted, OpeningFirst, DeathOpener | `weighted` and `reserve` give the Black budget and opening credit bounds for prices satisfying `Triangle`. The caller must still establish those inequalities and the appropriate final selection and price hypotheses. |
| DeathChecked | `supplied` constructs the previous interface from the two finite tests. `hit` proves search success for the true row from its numerical audit alone, using `corridor_ok` for walls. |
| VFastGrid, VFastScan, VFastSweep, VFastRow, VFastMemo, VFastAudit | `Exec.evaluateRow_eq` proves that the executable calculation agrees with the mathematical pair of base and surface. `Exec.checkFiles_ok` turns a successful Boolean check of all alternatives into `Audited`. |

## Scope and remaining assumptions

`Victim.minimum_of_files` requires `CheckedFiles` at both depths. Each file must retain every required emitted row through later filters, pass the numerical audit on every affordable alternative, and return a negative search result for every row. The numerical check takes proposed potentials and bids as inputs. A successful comparison against exported arrays alone does not establish those file-wide facts in the kernel.

The model interprets the loops of `deaths.h`, `survive.h` and the wall construction in `potential.h` on normalized records. Bitboards are represented by predicates and finite scans, and the breadth-first officer distances have nine layers. Pawn distance uses the empty-board formula. The model takes a minimum with 99 for skipped writes and uses the bounded eight-bit submask identity. Distance tables and the survivor bill replace the C++ path cache and one-step shortcuts. The proof covers this Lean algorithm on valid plays. It does not certify C++ compilation, cache implementation, malformed record handling or external archive contents.

`VictimMemoRun.lean` is a differential test driver. It accepts the path to `Audit/prices.txt` and an optional row count. It checks 64 wall bits and 64 victim prices per row. The exported potential base is a different quantity from the survivor reserve, so this driver does not compare the latter.

The 32 control rows were exported by `Audit/collect.py`, which exits if the C++ potential base is the impossible sentinel. This sample therefore cannot exercise that early exit. The full numerical obligation requires `Exec.checkFiles rows pot bid = true` (or an equivalent proof) for every archive row and its promotion alternatives, including the ones omitted by the sample. The comparator neither checks all task inequalities nor discharges the exhaustive search.

## Native tests in this release

The compiled checker caches each officer's obstacle array before the breadth-first scan. The equation in VFastGrid still shows equality to the original mathematical table. In Benchmark, VictimAuditRun.lean computes the actual numerical surface, requires the computed reserve to fit, compares all 64 wall bits and 64 victim prices, and runs the endpoints and movement audit on the recomputed surface. The driver uses the exported proposals as input. The original 32 controls, the stratified 657 rows and 56 promotion configurations passed. These are execution tests. See Benchmark/victim_sample.py for the sampled rows and timings.
