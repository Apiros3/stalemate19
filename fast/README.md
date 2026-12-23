# Matched search performance

The measurements use Lean 4.19.0 and C++20 on an AMD EPYC 9V74 Linux worker. Native DFS speed is the target. The input consists of a candidate and the proposed potential values exported from the archived C++ code. The Lean executable is entirely Lean. The separate C sampler observes the running program and is never linked into a search or proof.

## How the comparison works

`reference.sh` makes a local copy of the original search.cpp with the single call that builds the potentials removed. It checks that exactly one line was removed. `reference.cpp` loads the proposals and calls the original Solver::run including the ordinary C++ move generator, prunes and cache. FastBench.lean reads the same input, constructs the board tables and calls Fast.run. Both drivers check the expected answer, cutoff status and exact visit count after each call. The C++ table exporter runs the original solver separately. No outcomes or target counts are passed to the recursive Lean search.

Both sides use release settings and x86-64-v3. The Lean compiler emits C, then leanc uses link-time optimization. The flags-only build uses precisely these options on the unmodified Lean port. The original baseline uses the earlier build script. On x86-64 Linux with Lean 4.19.0 and g++ on PATH, run these commands from this directory in a disposable copy.

```sh
bash ../StalemateVerification/Benchmark/tools.sh
bash reference.sh
bash build.sh
./reference < dev.txt
./fast dev.txt
python3 evidence.py
```

## Profiling and changes

The interrupted instruction sampler collects every 1 ms of requested process CPU time, subject to the host timer resolution. It records instruction pointers only, with no stack attribution. The original run had 3,132 samples. The most common named functions included array reads (8.3%), small allocations (7.3%), frees (7.0%) and reference-count cleanup (6.2%). Travel scans, array iteration and move generation were also prominent. In the final 434-sample profile the two hottest symbols were the specialized source loop and the move visitor. Percentages are approximate, particularly for the shorter run. Files profile-old.log, profile-flags.log and v3.profile contain the distributions.

1. Stream moves to the child search in the same order, stopping at a cutoff or a successful result. Keep the cache owned by the traversal while visiting siblings. An intermediate version retained a reference to it in a closure, which forced copies. The final program removed that closure.
2. Update the travel sum, current victim mask and forced source mask after a move. Recompute when White has a pending castle. Black can capture only a White man without a required destination.
3. Restrict generation by the same missing-piece rules that the visitor checks. Combine updates for ordinary quiet moves into one board record. Use fixed multipliers in the flags calculation and explicit recursive loops for reachability, rays and group inspection.
4. Retain the 1,500,000-visit cutoff, fresh 32,768-slot restart table, original hash and full key checks. Promotions, en passant, castling and the 19-ply positive control are supported.

To repeat the profiles, use the following commands after the build. The raw PC files depend on the exact binaries, so the archive includes the symbolic profiles.

```sh
bash flags.sh
gcc -O2 -shared -fPIC sampler.c -o sampler.so -ldl
for program in ../StalemateVerification/Benchmark/bitbench ./flags ./fast; do
  LD_PRELOAD="$PWD/sampler.so" SAMPLES=pcs "$program" dev.txt
  python3 summarize.py "$program" pcs
done
```

## Logged comparisons

Each input line has 414 integers. The first four identify plies, one-based archive row, cached pass, and alternative promotion. The final two give the expected status and count. Output columns give those four identifiers followed by actual status, visits, setup nanoseconds and DFS nanoseconds. The C++ setup column is a placeholder set to zero. JSON CPU seconds include process startup, loading and setup. Per-line DFS nanoseconds use a monotonic elapsed clock and include scheduling delays. Primary ratios use aggregate CPU seconds. Work overlapped with other processes.

The original 657-row sample is stratified by historical node counts within each depth with seed 1952, including the largest row in the highest band. The 518 extra rows were drawn with seed 20261223 after excluding that sample, the control set and the second-largest row. They were held out from optimization. Some also occur in the broad regression. The control includes the known positive game. The broad comparison covers the entire 17-ply file and all completed 18-ply rows with at most 10,000 visits. The regression includes both promotion tags for all 28 ambiguous rows. The summary counts overlapping archive rows only once and excludes the positive game.

For the CPU projection, combine CPU times and visits within each depth and band. Scale by population divided by sample size through 1,000 historical visits, and by full fresh visits divided by sampled visits above that. The full workload includes all discarded cutoff visits. A second calculation uses the paired sample's per-line elapsed timings. It gives 5.03× instead of the pooled CPU estimate of 4.23×. These are sensitivity checks, without a statistical confidence interval. The heaviest bands have few observations. The 657-row single-process replay and the individual band runs use the same sample, so their timings are never pooled as independent observations.

Reproduce measurements after the build. The following commands replace timing logs. To re-export proposals with C++, move existing measures/*.txt and paired/*.txt to a different directory first. The following assumes an otherwise fresh copy.

```sh
python3 compare.py measures fast 3 first second control
python3 compare.py measures fast 2 bands
mkdir -p paired
cp measures/band*.txt paired/
python3 compare.py paired fast 1 sample control second
python3 holdout.py 3
python3 broad.py 3
BASELINE=1 python3 compare.py beforeafter fast 1 control
../StalemateVerification/Benchmark/bitbench ../StalemateVerification/Benchmark/moderate >original.log
python3 evidence.py
```

## Proof scope

`StreamProof.lean` proves that streaming a callback defined on moves alone agrees with folding it over Board.gen, with early stopping and identical order, for a running initial accumulator and either color. The fast visitor also receives source and kind directly, so applying this lemma to it requires the board identity and occupancy correspondence. `Reach.lean` proves the must-move mask calculation for a 16-bit missing mask. `Interface.lean` proves the single-piece distance update from the local identity equations and combines the candidate and original-bitboard criteria. The remaining board invariants, the optimized traversal relation and the concrete archive proofs are still open.
