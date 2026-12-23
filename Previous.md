# Stalemate in 19 plies • optimized Lean search

**The measured native search meets the 2–5× target on both main samples. The Lean proof of minimality remains conditional.** This update preserves the previous package inside StalemateVerification, adds the candidate proofs in its Generation subdirectory, and uses the same recursive algorithm, archives and case definitions.

## Performance

| Matched run | Node visits | C++ CPU seconds | Lean CPU seconds | Lean / C++ |
| --- | ---: | ---: | ---: | ---: |
| Single-process repeat, 657 stratified rows | 277,602,849 | 35.18 | 156.15 | 4.44× |
| Second draw, 518 different rows | 379,636,204 | 47.52 | 204.52 | 4.30× |
| Largest individual row, included in the first sample | 136,400,724 | 17.81 | 75.73 | 4.25× |
| Second largest, single-process repeat | 133,040,365 | 18.52 | 89.74 | 4.84× |
| Direct before-and-after controls | 25,579,142 | 3.13 | 11.45 | 3.66× |

The earlier Lean build took 57.75 CPU seconds on the same before-and-after controls, a 5.04× speedup. Timings vary. A different run of those controls took 5.17× C++ time, and one cost band reached 5.51×. No per-case or machine-independent upper bound is claimed.

Across the differential runs, **190,455 of the 219,695 original rows** agreed with C++ on outcomes and visit counts. Overlaps are counted once. These rows contain 1,049,859,723 of 15,275,800,915 visits, or 6.87% of the total. The known positive 19-ply example also matched. No new complete archive search was run.

Applying the pooled CPU rates by depth and cost band gives **8,545 CPU seconds, about 2.4 hours**, for the Lean DFS with supplied proposals. A projection from per-call elapsed time in the first sample gives 2.7 hours. Neither includes the numerical audit, candidate generation or kernel verification. The earlier estimate in StalemateVerification/README.md refers to the previous build. See [fast/README.md](fast/README.md) for the methods and [fast/summary.log](fast/summary.log) for every band.

## Formal status

* [fast/Interface.lean](fast/Interface.lean) contains the joint theorem `BitSearch.Fast.archive_minimum`. It uses the corrected candidate criteria and the original bitboard batch checker. Its hypotheses still require configured candidate generation, local representation proofs and successful numerical and search checks on both complete files.
* [equiv/Equivalence.md](equiv/Equivalence.md) describes the conditional simulation from the original bitboard traversal to the verified indexed model. The recursion, early cutoff, memoized restart and promotion retries preserve the answer and counts under explicit conditions on local states, guards, ordered children and cache transitions. Those conditions remain to be proved across all reachable states.
* The optimized traversal has separate local proofs. These cover streaming move order, promotions, castling order, quiet board updates, attack checks, travel-cost deltas, group and reachability masks, cache flags, and additional filters under their stated assumptions. See [memokey/MemoKey.md](memokey/MemoKey.md) and fast/StreamProof.lean. A full invariant relating Fast.go to BitSearch.go remains open.
* [Generation.md](StalemateVerification/Generation/Generation.md) details the weighted filters, matching inputs and the corrected rook premise. The previous all-origin castling bound failed for many rows. The correct corner-rook inequalities passed throughout the archives. Remaining obligations include the capture metric, disjoint payments for defenders and exhaustive archive membership.

## Reproduction

Use Lean 4.19.0, Python 3.10+ and, for native measurements, Linux x86-64-v3 with g++ supporting C++20. Start in this directory. The first two commands require no compilation or internet access.

```sh
sha256sum --quiet -c SHA256SUMS
python3 fast/evidence.py
python3 StalemateVerification/check.py --jobs 4 --keep
python3 check_new.py 4
```

The original 274-module build and price controls passed. The extension check compiles 51 modules, including the three original bitboard imports, with warnings treated as errors. The logs are rebuild.log and check-new-full.log. The old and new memo modules are named BitMemoDFS and CacheTransfer here so that Lean can import them together. The strict checks include the joint interface. The source files and measurements contain no compiled binaries. To rebuild the benchmark, follow fast/README.md.
