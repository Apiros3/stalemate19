# Loader and move generation checks

The loader proofs compare the two Lean representations used by the search. The static check covers the blocker mask and every group of permitted destinations, including promotion alternatives. It also checks the group tags, uniqueness of the reference square lists, and membership in the board.

* `ProbeValue.lean` proves the cost fields agree, using the separately checked geometry prices where the price table is required.
* `ProbeHome.lean` proves the home-square count using the SWAR popcount theorem.
* `ProbeCheck.lean` defines the finite test. `ProbeTable.lean` states the semantic relation, and `ProbeLoader.lean` proves `variants_loaded`. The checked masks and groups are independent of the potential proposal.
* `ProbeAll.lean` provides list composition and extraction. In particular, `each_checked` and `variants_loaded` turn a successful list check into the loader relation for each alternative.

After the core Lean modules and the native objects from `scale/build.py` are available, use the same Lean 4.19 toolchain as the search.

```sh
python3 value/certTables.py --proof scale/proofAll
```

The two phases may instead run separately. Use `--prepare-only` after the search has emitted its source tree. Use `--link-only` after `Replay.olean` finishes. Add `value/loaderProof` to `LEAN_PATH` to load `ReplayTables`.

The first phase decodes each generated leaf's text with the same Lean function used by the replay. It uses `native_decide`, which trusts the Lean compiler and native reduction. The second phase connects each leaf result to its original `.rows` by definitional equality, composes append nodes, and exports `Replay.oddTables` and `Replay.evenTables`. A stale or different leaf cannot be substituted just because it has the same size. Compilation of the final bridge is necessary to claim this connection. This check does not prove that the archive covers every generated candidate.

## Castling

Compile the following modules in order after their imports are built.

1. `ProbeCastles` unrolls the actual two-iteration castling loop in order and proves issuance.
2. `ProbeTransit` proves the attack tests agree before and after moving the king to the transit square, provided its starting square is safe. A newly exposed slider would already have attacked the king there.
3. `ProbeOffers` reduces the filtered reference move list to the two possible king moves.
4. `ProbeRights` uses the board and identity invariants to place the original king and rook and identify the exact source mask.
5. `ProbeChoice` compares the reference tests and captures all move identity fields.
6. `ProbeCastleJoin` composes the ordered lists. `ProbeCastleEq` discharges the geometric assumptions from the attack and line-clearance proofs.

The result `BitSearch.Correct.Physical.castleMoves_eq` is proved for arbitrary source and destination masks on states satisfying the history and alignment hypotheses. The proof has no dependence on native reduction.

## Coverage optimizations

`SpeedPawns` represents the sparse pawn lists by masks. `SpeedPrice` memoizes pawn prices. `SpeedCalls` precomputes the choices and counter updates for each pawn origin and budget, as well as king squares affordable in each mode. `ProbeWalkFast` caches the decision procedures and output fields used throughout officer recursion. Its `PredBank` wrapper keeps the cache construction outside the square lookup in Lean 4.19's generated C code.

The equalities `cachedTotal_eq`, `calls_eq`, `kingSquares_eq`, and `walk_eq` hold for arbitrary inputs. `calls_eq` and `walk_eq` preserve the supplied callback. None of these equalities represents a completed coverage run.

`RapidEndChecks` imports `RapidOffer`. It verifies direct blocker decisions and end-position enumeration, including the order of choices. `RapidFee` also imports `ReserveFast`. It shares the zero-budget survivor table across budget probes and evaluates each successful test once. It preserves the final sentinel probe and the ordering of alternatives. The equalities `endDirect_eq`, `fastAffordable_eq` and `fastFee_eq` hold for arbitrary inputs.

## Independent timing and counting tools

The files under `value/census` are optional diagnostics. They supply no proof premises. After building the native dependencies, run the following from that directory.

```sh
python3 compile.py SlotTable GateProfile
./SlotTable > tables
g++ -std=c++17 -O3 -mpopcnt -o counts counts.cpp
./counts < tables > counts.csv
./GateProfile 1 256 0 18 > gates.csv
./GateProfile 2 4 0 18 > active.csv
python3 callsbuild.py
for i in 3 4 0 1 2; do time ./CallsProfile "$i" 8 0 7 6 14; done
python3 stepbuild.py
time ./StepProfile 8 0 7 6 14 0 17 21 12
```

The count enumerates the slot choices using the tables exported from Lean. The profiles measure selected stages. A successful traversal using a callback that always returns true cannot establish coverage or replay success.
