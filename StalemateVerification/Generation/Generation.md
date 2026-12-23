# Candidate generation after the plan filters

The entry point is `Chess.Post.minimum_configured` in PostPipeline.lean. This theorem remains **conditional**. All 15 Post modules were checked in Lean 4.19.0 with warnings treated as errors. See build.log for the reported axiom dependencies.

## What changed

* PostDistance, PostWeighted, PostFloor, PostMetrics and PostRates discharge both `Static` premises from the raw candidate record. The proofs handle direct movement and a discounted first capture at a White home square, pawn progress, promotions, castling, and the lower prices of compulsory tasks.
* PostImprove and PostGet prove a separate link to the nine masks used by `Path::get`. The theorem `Tables.affordable` concerns genuine defenders and budgets through 18. This is a threshold equivalence, allowing sentinels outside the budget.
* PostInput, PostJobs, PostMoves and PostBills derive the matching input, forbidden squares, distinct job list, distances, candidate flags, victim links and Black move budget. PostPipeline derives the receipts from a payment schedule. The schedule still needs to be constructed.
* PostRook, PostReserve and PostGuard replace the old capture filter's all-origin rook inequality throughout the ledger, opening reserve, weighted bound, four filters and coverage implication. A legal castle preserves the identity of the rook from that corner. The proof mirrors the legal prefix and applies the existing castling-rights invariant. The weaker `Guard.Safe.joint` needs only the two inequalities for the correct original rooks. The new pipeline uses the same `Accepted` predicate and numerical batch checks.

## Why the rook guard matters

The old `Victim.Triangle.joint` required a free castling relocation even for a promoted rook or the opposite rook. CheckRooks.cpp computes the capture tables on archived rows and checks the rook columns 1, 2 and 17. At least one overstrong inequality fails on 22,401 of 29,825 rows for 17 plies and 135,302 of 189,870 for 18 plies. On row 3 for 17 plies, a rook from a8 costs 1 on h8 and 2 on f8. The program exits with status 3 on any failure for the appropriate rook. Both archive checks completed successfully. This diagnoses a proof premise, with no evidence here of a lost legal castle in C++.

## Remaining work

1. `Remaining.capture` still requires a concrete capture metric with initialization, legal edge inequalities, guarded castling and reserve rates. The weighted bucket computation, cutoffs, promotion representation and correspondence to the C++ tables require proof.
2. `Remaining.payments` requires a disjoint assignment of victim origins to surviving defenders, including admissibility, aggregate White and quiet costs, the joint budget and first-move reserve.
3. `Saved` requires exhaustive membership of every eligible accepted row in the archive. This still includes enumeration and the connection from the concrete masks, group construction, matching table and filtering code to Lean. The structural results do not verify a compiled C++ program.
4. Both archive batches require successful numerical audits and negative recursive evaluations.

## Reproducing the checks

Run in this directory with Lean 4.19.0 on PATH after building the existing Lean modules into ../.build. If located elsewhere, set LEAN_PATH to the directory containing their .olean files and adjust the C++ directory below.

```bash
set -euo pipefail
bash check.sh
export LEAN_PATH="${LEAN_PATH:-../.build}:$PWD"
cpp=../Cpp
lean -j1 -s 65536 -DwarningAsError=true --run CheckHomes.lean > homes.txt
g++ -std=c++20 -O3 -I"$cpp/src" CheckHomes.cpp -o checkHomes
./checkHomes < homes.txt
g++ -std=c++20 -O3 -I"$cpp/src" CheckRooks.cpp -o checkRooks
for n in 17 18; do
  gzip -cd "$cpp/cases$n.txt.gz" | ./checkRooks
done
```

CheckHomes exports uncompressed terms from Lean. C++ takes the minima for all 65,536 masks, 64 squares, 16 ordinary tags and two filters and compares with the source `Path::get`. All 134,217,728 comparisons passed, as did the 64 cheap prices and 896 applicable ordinary matching distances. This differential test excludes promotion tags and is separate from the kernel proofs.
