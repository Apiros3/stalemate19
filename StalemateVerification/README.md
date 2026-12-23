# Shortest stalemate • Lean verification and measurements

**The 19-ply example is checked. The lower bound is still conditional.** This package continues the given C++ search, with its original two archives and preprocessing rules. It covers 29,825 rows at the 17-ply ceiling and 189,870 at the 18-ply ceiling. The earlier 213,410 excluded 6,285 rows by another test. The benchmarks here use all 219,695 source rows as their population.

## What the theorem says

Start with `Lean/Verification.lean`. The kernel checked `Chess.Verification.minimum` using only the usual Lean axioms `propext`, `Classical.choice` and `Quot.sound`. It concludes `LeastStalemate 19` given a generation proof and a successful Boolean check for each archive. No complete pair of such proofs is supplied. Each Boolean check combines the numerical audit and the recursive search.

| Component | Checked in Lean | Outstanding |
| --- | --- | --- |
| Generation | `FilterFiles` proves acceptance under local conditions and derives retention from `Post.Pipeline`. This includes two strong tests, the light and capture tests, and a matching branch given payments. | Instantiate the concrete rates and geometry, construct the matching payment schedules, and show that the generator actually saved every required accepted row. See [Filter.md](Filter.md). |
| Victim costs | `DeathResult` proves the survivor reserve and the inequalities for pricing captures. `DeathFromRow` reconstructs the surface from a record. `VFastAudit` proves the executable computation correct and reduces the file obligation to a finite test. | Prove the audit succeeds on every relevant alternative with its actual prices and bids. See [Victim.md](Victim.md). |
| Search | `FastChildren`, `IndexedDFS` and `IndexedMemo` prove equivalence for ordered moves, array indexing, pruning, the interrupted pass and the cached restart. `IndexedFiles` supports separate chunks. | Prove the full negative search evaluations. The kernel sample covers 14 rows in a joint result plus two separate 50-node results. They use supplied prices. |
| Game | `Loyd.lean` supplies the 19-ply example. The reduction to two normalized windows and the DFS implications are in the existing development. | Apply the joint theorem to concrete files. |

The model tracks the algorithm. It does not certify the C++ binary, compiler, parsing, or external files. The price checker and search must use the same proposed potential for a given alternative. The combined theorem enforces this requirement.

## Measurements

| Method | Observed | Projection for the archive |
| --- | --- | --- |
| C++ fresh replay | No hits, 2,090 restarts, 15,275,800,915 visits including cutoffs | Completed in 2,016 CPU seconds and 540 seconds elapsed with four workers |
| Indexed Lean model, compiled | Six paired controls went from 29.868 to 1.816 seconds. It also found the 19-ply control in 44.835 seconds. | Roughly 16.5 single-worker days for the DFS with supplied prices |
| Lean bitboard implementation, compiled | 190,344 distinct original rows agreed on results and counts. The two largest cases took 334 and 393 seconds elapsed. | About 11.3 CPU hours for the DFS with supplied prices. Equivalence remains unproved. |
| Lean numerical checker, compiled | 657 sampled rows plus both interpretations of the 28 ambiguous rows passed using recomputed surfaces | About 5 CPU hours separately, excluding proposal construction |
| Lean kernel | Two 50-node split checks took 69 and 102 CPU seconds, peaking at 2.76 and 2.98 GiB. A 12,202-node trial hit the direct-check memory threshold. | No defensible full verification time. A constant-rate illustration from five shallow split tests alone gives roughly 1,100 core-years. |

The compiled projections omit proof checking and candidate generation. The indexed and bitboard DFS estimates are alternative implementations. Only the indexed one has a general equivalence proof. Native execution does not supply the kernel with the required equalities. The two large bitboard examples account for 269,441,089 visits. In total the bitboard comparison covered 713,406,653 visits, about 4.7% of the work despite covering 86.6% of the rows.

## Reproduction

Use Lean 4.19.0, Python 3.10 or newer and, for the C++ comparisons, x86-64 Linux with SSE4.2 and a C++20 compiler. From this directory run the following commands.

```sh
sha256sum -c SHA256SUMS
python3 check.py --keep --jobs 4
python3 audit_logs.py
python3 Benchmark/evidence.py
python3 Benchmark/estimate.py
python3 Benchmark/victim_sample.py report
LEAN_PATH="$PWD/.build" python3 KernelBench/verify.py --out KernelBench/build
python3 KernelBench/crosscheck.py
```

The 274 main modules were checked by a clean 257-module build followed by incremental verification of the additions and updated dependencies. See `Logs/freshcheck.log`, `Logs/morecheck.log` and `Logs/verification.log`. The two larger proofs are separate from the main sample run. See [KernelBench/README.md](KernelBench/README.md) for them and [Benchmark/README.md](Benchmark/README.md) for native reruns. [Previous.md](Previous.md) records the earlier proof map and prior measurements. Earlier counts and outstanding obligations there describe that release.
