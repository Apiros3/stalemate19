# Capture and weighted-filter controls

Use Lean 4.19.0. Set LEAN_PATH to include the compiled source directories, including the directory with WeightedTests, SeedGate and SeedSparse. Set SRC to the original StalemateVerification/Cpp/src directory. Run the following in this test directory.

```bash
set -euo pipefail
g++ -std=c++20 -O2 -I "$SRC" Compare.cpp -o compare
./compare <rows.txt | lean -s 131072 -j1 -DwarningAsError=true --run Compare.lean
lean -s 131072 -j1 -DwarningAsError=true --run WeightedReplay.lean <rows.txt
lean -s 131072 -j1 -DwarningAsError=true --run Run.lean
lean -s 131072 -j1 -DwarningAsError=true --run BenchGate.lean
lean -s 131072 -j1 -DwarningAsError=true --run BenchSparse.lean
python3 count.py "$SRC" --guards
```

The 15 rows include both castling directions, a promotion, and ordinary positions. The first field identifies the window. The remaining 23 columns come verbatim from the C++ case files. Compare.cpp uses the original deaths.h and mob/capture.h. For each row it emits the reserve, 64 destination charges, 64 fixed flags and the 64 × 20 price table clipped to the first inadmissible price. Compare.lean evaluates the corresponding Lean functions. The saved run in compare.log matched every value. These checks use an actual C++ table and cover 19,200 clipped prices. They are separate from the universal Lean theorems about the mathematical model.

WeightedReplay.lean reconstructs the three scalar budgets from the row and window. It checks all four weighted covers with the version integrated into ScanRows. The logs from three runs were combined in weighted.log in input order. All 15 passed. These smoke tests do not assert membership in the candidate traversal or verify a negative recursive search. The interpreter can spend a minute or longer on one sample. No native-decide axiom is used in these test files.

## Initial branch costs

The script count.py instruments the C++ enumeration before piece recursion. Each line gives the exact pawn budget, supplemental pass flag, pawn slot vectors, affordable king tuples, tuples passing the common guards, and the number of C++ officer starts for the latter. The last two fields are zero in the faster run without --guards. The empty supplementary pass at budget zero contributes nothing. The logged C++ counts are empirical, and no formal identification of its complete enumeration with the Lean list is assumed.

| Stage | Count |
|---|---:|
| Pawn vectors | 323,029,354 |
| King tuples | 2,455,082,914 |
| Common C++ guard survivors | 874,653,015 |
| Eligible C++ officer starts | 48,897,620,965 |

A direct 256-way subset expansion of this many king tuples would entail 628,501,225,984 subset tests per window. This is a workload estimate for an uninterrupted scan. The equality theorem Gate.quickAll_eq allows the king-wide tests to run once per tuple and precomputes the home demand independently of pawns. It preserves the original Lean callback result, including all legal promotion choices. Further bitboard acceleration of the inner officer tests is important before attempting all shards.

Run.log times 48 complete original Seed.cuts evaluations under the interpreter. BenchGate.log and BenchSparse.log measure only the hoisted common guards with the same eight home pawns. The latter two workloads were 64 and 6,400 tuples. The 1,201 ms and 3,417 ms samples correspond to 18.8 ms and 0.53 ms per tuple, respectively, including table startup. The samples ran alongside other jobs and are illustrative. They are not native timings or end-to-end verification estimates.
