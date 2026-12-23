> Historical notes from the previous release. See README.md for the current statements, file counts and measurements.

# The stalemate search in Lean 4.19.0

**Status.** The recursive search has been ported. Lean proves the pruning implications under explicit conditions on the generated record and its preprocessing data. Lean also derives a 23-field candidate from a legal normalized stalemate through the modeled enumerator and survivor test. The proof that every such candidate survives the later file filters is incomplete. There is no unconditional proof of a 19-ply minimum in this package.

The original C++ sources and two candidate archives are under `Cpp`. The proof modules are under `Lean` and the extra controls under `Audit`. The runnable model uses legal chess moves, labeled pieces, and the same search decisions as `Cpp/src/search.cpp`. No C++ result is loaded as a theorem.

## Results in this archive

The clean build checked 225 Lean modules. The seven subsequent modules that finish the modeled survivor loop, construct a row and connect it to the search were checked against the existing dependencies. All 232 passed with warnings treated as errors. See `Logs/check.txt` and `Logs/survivor.txt`. The three Lean files in `Audit` were checked separately. The central results report only standard Lean axioms. No proof in those sources uses `sorry` or `native_decide`.

| Test | 17-ply batch | 18-ply batch | Total |
| --- | ---: | ---: | ---: |
| Archived records | 29,825 | 189,870 | 219,695 |
| Extra queen interpretations | 0 | 28 | 28 |
| Runtime checks of fixed squares, task prices and movement inequalities | 29,825 | 189,898 | 219,723 |
| Records with a direct Lean versus C++ DFS comparison | 21,851 | 81,001 | 102,852 |
| Literal recursive rejections reduced in the Lean kernel | 3 | 3 | 6 |

All the numerical checks passed. Across 102,880 DFS calls including the promotion retries, the found flag and node count agreed each time. The calls visited 817,093 nodes in total. There are 116,843 archived records outside that comparison. The six kernel examples have zero, one and two visited nodes per batch. They were selected to make complete kernel evaluation practical. The positive path test admitted the 19 moves of the Loyd game and accepted its terminal board. An independent attempt to find that line by unrestricted native Lean search on its record timed out after 30 minutes. The expected count in `Audit/positive.txt` is the C++ result. No completed comparison is claimed for that run.

The earlier figure of 213,410 was the remainder after 6,285 records were discharged by a different test. Here the starting point is both original archives. The results above apply to the direct port, with no subtraction or addition for prior work.

Two additional kernel checks use compact literal tables. `Audit/PriceCompact.lean` verifies the wall condition and constructs `Tariffs` for the 19-ply record. `Audit/PriceNegative.lean` verifies the corresponding facts and the recursive rejection for row 608 of the 18-ply archive. This is the same row as `Trial16`. They prove the implications for the supplied death-square data. The underlying victim-reachability certificates are still required.

Run `python3 audit_logs.py` to check the counts against the manifests, archive row numbers and included reports. It also checks the six embedded arrays and the two compact encodings against the sample exports. The script checks consistency of the evidence and does not rerun the solver.

## How to read the result

Start with `Lean/SurvivorPaths.lean`. The theorem `Chess.Cpp.Survivor.candidate_of_play` starts from the legal move interpreter for a normalized 17- or 18-ply window. A stalemate at any supported length produces a choice of identities, castling mode, branch through the C++ loops, and a row satisfying `ReadyRow`. It requires no archive or external reachability data.

The survivor loop is a mathematical model of the source. The eight-bit update in `MaskStep.lean` and `SurvivorLoop.lean` proves the true subset cannot be skipped. The two-move charges for forced and optional returns fit by `ReturnBudget.lean`. The predecessor scan admits this choice by `PeelUsed.lean`. In `SurvivorUsed.lean`, the model runs the increasing budget loop until its first success. Earlier successes are harmless because they only reduce the cost used later. `EmitRow.lean` proves the record layout, including both masks, and the corrected budget. `SurvivorPaths.lean` proves the reach inequalities for the nine-layer breadth-first search and discharges the obstacle condition for this loop. Pawns use the empty-board distance formula. Fixed men are excluded from their own obstacle set, with `moving_walls` showing this does not change the obstacles for a moving piece.

The theorem `Chess.Cpp.Survivor.search_hit` in `SearchChain.lean` connects the row to the recursive search, given the pricing certificates. The final theorem `minimum_of_archives` in `SurvivorPaths.lean` uses two values of `Remaining`, one per batch. Neither value has been constructed. The earlier interface `Chess.Cpp.minimum_of_checked` in `CppCriterion.lean` is retained for comparison. The newer theorem derives the subset choice, first passing budget and row instead of requesting a retained row with a premise about its last column.

| Field of `Remaining` | Required fact | Present evidence |
| --- | --- | --- |
| `filters` | The computed row appears in the final archive for a genuine game. | The modeled enumerator reaches the row, including the cover and survivor tests. The remaining filters in `strong.cpp`, `bounds.cpp` and `match.cpp`, plus correspondence to the files, still need proof. |
| `prices` | The compatible promotion branch has sound numerical inputs. | `CppCheckedData.lean` reduces this to finite checks, reach geometry, home blockers and death-square costs. The separate cost-writing loop in `deaths.h` still needs verification. |
| `results` | Every row fails the modeled, restarted search. | Six concrete configurations have kernel reductions. A larger native cross-check is recorded separately. There is no kernel proof of both full batches. |

For the central implication see `Chess.Cpp.solve_complete` in `CppCorrect.lean`. Given a legal continuation, the matching endpoint facts, the weighted movement inequalities, the geometric and victim-price bounds, and the two global budgets, the DFS succeeds. No assumption says the child was enumerated, the masks passed, or every intermediate slack was nonnegative. The proof derives those facts. The clock assumptions are inequalities so a game may end early. The converse, `found_game` in `CppDepth.lean`, produces a legal trace ending at stalemate from a successful search even with arbitrary prices.

The proof uses White for the player about to be stalemated. In normalized odd games Black moves first. The older `window_normalized` theorem uses a reversible four-ply opening and reflection of ranks with exchanged colors. Thus the two calls with ceilings 17 and 18 also cover lengths 15 and 16. `Loyd.lean` checks the 19-ply witness on the ordinary initial board.

## C++ to Lean map

| Original code | Lean code and the proved fact |
| --- | --- |
| `Board::gen`, `make`, king safety | `Chess`, `Ledger`, `CppModel`, `CppDepth`. Every legal move is offered. Children are ordered by source and destination, with Q/R/B/N promotions and castling last. Self-check, en passant and both rights are represented. |
| `setup`, record fields and promotion retry | `CppSetup`, `CppAlternatives`, `CppLayout`, `CppRows`. The correct interpretation of a shared rook/queen promotion tag occurs among the C++ choices. Pins, blockers and fallback are tied to the endpoint. |
| `need`, `cost`, `ex`, `doomed`, White source and move tests | `CppTravel` through `CppSafe`, `CppRelax`, `CppVictims`. Travel plus moves of men due to disappear fits the available time. Castling relocation, vacating a castle lane, the promotion type, and the incremental cost test are included. |
| `captures` and time | `CppCapture`. The current White population minus the final population counts precisely the remaining captures. Each legal step consumes the right clock. |
| `req`, `ngr`, `nextra`, `needsmove`, `dst` | `Groups` and the `Group*` files. Disjoint required arrivals and the distinct costs of uncovered captures justify the counts. Equality forces the destination masks. The possible castle rook, en passant and moves by future victims are included. |
| `slack`, `next`, task prices | `CppBank`, `CppSlack`, `CppPrices`, `CppPriceCheck`, `CppOffer*`, `GroupFunding`, `GroupCombine`. Both real rook and king displacements enter the balance. Lost victims are debited by the moves actually made. Credit retained by surviving pawn captures and live defender credit fund separate tasks. |
| `deaths.h`, `survive.h` | `CppFixed`, `CppWalls`, `Death*`, `Peel*`. Reachability inequalities and price writes imply the bound on each real capture. The actual home-departure case admits the ordered predecessor scan. The modeled survivor search has proved geometry and obstacle selection. The separate death-price arrays remain explicit inputs. |
| DFS recursion, cache, interrupt and restart | `CppModel`, `MemoDFS` through `MemoPacked`. Replacement on a miss is sound even for arbitrary slot collisions. A full-key hit cannot be an active ancestor. Packed fields preserve the relevant state within their proved ranges. `MemoDFS.cpp_restart` preserves the found flag for the 1,500,000-node cutoff and fresh 15-bit cache. |
| `enumerate.cpp` and `mob/cover.h` | `ThroughPlans`, `PlanGuards`, `CoverTable` and their imports. A real trace determines the pawn batch, initial officer mask, king and promotion choices, placements, pin or block subset and compressed cover solution. The optimized cover proof includes dominated choices, common squares, minimum costs and optional defender masks. |

The DFS is executable. The generation and reverse-scan proofs use mathematical predicates and a witness for the path that must exist in the C++ loops. They model the set of reachable squares and frontiers, omitting implementation details such as cached distance lookups. Some of those definitions are noncomputable. There is no verified translation of the C++ binary, bitboard tables, compiler, memory layout, parsing, or file I/O. The C++ cache uses a generation counter. The executable restart model uses a fresh table for each root, and a separate packing result includes the generation field. Counts are mathematical integers. The returned search result keeps the found bit and node count. It omits diagnostic histograms and the printed game string.

## Why negative slack is a sound cut under the price assumptions

The move price for Black is one plus twice the payment. The payment is two on a quiet move and the captured White man's paid count on a capture. The root allowance is therefore five times the Black clock, minus four times the required captures, plus twice the spare White victim budget. The C++ base subtracts the initial Black credit from the total task prices.

`balance_step` proves conservation on a real move. `change_nonpos` proves that future moves cannot increase slack. The two inputs are a bound on the increase of the moving Black man's credit, including a free castling rook, and a lower bound on the payment at each capture. `prefix_nonnegative` works backward from the final board and the reserved offers. This explains why no negative-slack prefix can lead to the designated solution. An optimal assignment is unnecessary. Any set of task prices satisfying the finite inequalities gives the same implication.

The finite checker reads the C++ task prices, walls, cost array and value table as proposals. It checks every eligible task destination and every edge of a relaxed movement graph, including promotions. It checks the root price sum and the fixed-square condition. It does **not** establish that the supplied capture costs lower-bound every actual victim's journey. That requires `Deaths.Geometry`, `Deaths.HomeRule` and `Deaths.Writes`. See `Supplied.data` for the exact residual interface.

## Rebuild

Use Lean 4.19.0 on PATH and Python 3. The optional comparisons require an x86-64 C++20 compiler with SSE4.2 and the Lean native toolchain. Run from the unzipped directory.

```sh
python3 check.py --jobs 4
python3 check.py --jobs 4 --compare
python3 check.py --jobs 4 --batch --prices
python3 check.py --jobs 4 --positive
```

The first command builds the Lean modules from source in a fresh directory. Warnings are errors. The other commands also compile the model and regenerate the C++ sample output. The options can be combined. Two unrelated older exhaustive expressions, `Search.remaining` and `Padding.lastFour`, are marked noncomputable to avoid evaluating the unpruned game tree when initializing a native executable. Their logical definitions are unchanged. No project object files are needed.

- `--compare` compares the uncached search on 31 records, tests the 32 numerical proposals including the positive control, and follows the actual 19-ply witness through the guards. `Audit/Replay.lean` proves that an accepted line implies a search hit.
- `--batch` uses the one-based row numbers in `Audit/pick17.gz` and `Audit/pick18.gz`. The selection was made using earlier C++ counts at most 100. Each C++ result and count is recalculated, then Lean searches every configuration in the selection. It is deliberately weighted toward cheap records.
- `--prices` regenerates the prices for both full archives and every alternate queen interpretation. The native test compiles the executable definitions extracted verbatim by `Audit/runtime.py`. It also runs the original imported checker on the 32 controls. The extraction avoids initializing unrelated proof modules.
- `--positive` runs the full search on the Loyd record, which can take much longer than following the supplied moves. This optional command has no built-in timeout.

The six `Trial*` modules use `decide +kernel` on the complete recursive decision for the embedded row and table. Each concerns that literal input. The numerical arrays are data. These reductions alone do not establish that the C++ preprocessing generated correct prices. The larger batches use Lean's native runtime. Their printed counts do not create kernel theorems.
