# Lean kernel checks for the recursive search

The sample includes 14 supplied rows, seven from each archive. Six rows are the earlier controls. Each archive has one case at each of 0, 1, 2, 3, 5, 10 and 20 nodes as counted by the C++ solver. Each cost group uses the first archive row with that historical count and a single promotion interpretation. The extra 12,202-node trial uses row 3 of the 18-ply archive. Its unsplit checks hit the memory limit and it is excluded from the certificates.

## What the kernel verifies

The main module `FastChildren.lean` proves equality of the complete ordered child lists, including promotion and castling order. It moves the source and destination checks outside the per-move loop and shares the pseudo-legal test of promotions. Its theorem `Chess.Cpp.Fused.evaluate_eq` preserves the full answer, including the node count, for every input.

`NodeProof.lean` splits the check into one declaration per node. An untrusted traversal in `Trace.lean` proposes the child lists. Each `shape` theorem recomputes the ordered list in the kernel. A missing child or different child order would fail that check. `Fused.step` combines the child results into a full answer. This extra work trades CPU time for lower peak resident memory on these examples.

The literal certificates in `certificates/` prove rejection by the original `Chess.Cpp.evaluate` for each given proposal. Each split proof additionally checks the exact number of visits. `KernelBundle.lean` transfers the individual results to the restarted search with its 1,500,000-node cutoff and 15-bit table, using the existing `MemoDFS.cpp_restart` theorem. `Samples.lean` applies that theorem to both sample lists, with a single lookup function per list and arbitrary hash functions.

These proofs apply only to the supplied prices and rows. They establish no coverage of unsampled rows. The numerical entries come from the C++ preprocessing. The separate `crosscheck.py` compares all 16 records including the two larger checks, their base values and the 6,144 input prices against fresh exports. The packed version stores eight bits per price, low square first. That comparison is an external data consistency check.

## Reproduce the proofs

Use Python 3.10 or later and Lean 4.19.0. Set `LEAN_PATH` to an absolute directory containing the compiled main proof modules, including `CppCriterion`, `FastChildren` and `IndexedDFS`. Run from this directory. Building the literal certificates requires no C++ program. The cross-check and timing tests use a C++20 compiler on x86-64 with SSE4.2. Their `--root` option defaults to the parent directory containing `Cpp/` and `Audit/`.

```sh
python3 verify.py --out build
python3 crosscheck.py
python3 stats.py
```

## Reproduce the timings

Each row uses a fresh Lean process with one worker and a 120-second time limit. The monitor samples resident memory every 50 milliseconds on Linux and stops at 1,750 MiB. Recorded peaks can slightly exceed that threshold. The timeout applies only to proof checking. The CPU figure includes loading Lean, the imports and checking the declaration. It excludes generating the C++ prices and proposing the split trace. The timings are individual observations. Runtime and memory vary with machine load and the shape of the search.

```sh
export LEAN_PATH="$PWD/build:$LEAN_PATH"
python3 bench.py --out repetitions/controls --cases 17:8 18:57 17:41 18:608 17:384 18:770
python3 bench.py --out repetitions/measurements
python3 bench.py --out repetitions/fused --fused
python3 bench.py --out repetitions/packed --fused --packed --cases 17:41 18:608 17:384 18:770 17:4012 18:634 17:3975 18:53325 17:8459 18:1204 18:3 17:122 18:17252
python3 bench.py --out repetitions/splitrun --split --packed --cases 18:53325 17:8459 18:1204 17:122 18:17252
python3 bench.py --out repetitions/indexed --indexed --packed --cases 17:41 18:608 17:8459 18:1204 17:122 18:17252 18:3
```

`stats.py` summarizes the supplied logs. `merge.py` is a construction helper for regenerating `certificates/` from new runs. It expects the five original run directories beside it, including the successfully generated Lean files. To use it on repetitions, copy it to the repetitions directory first. The bundled certificates are already generated.

## Interpreting the timings

The direct array version hit the memory threshold on all nine timed cases with at least three nodes. On the three positive-node controls where the baseline and the fused packed version both finished, CPU time fell from 31.493 seconds to 10.961 seconds in total. That comparison combines both optimizations.

All five split checks completed. Their 65 visits together took 148.495 CPU seconds. At that observed ratio, a hypothetical 15.276 billion visits including discarded passes would consume about 1,106 core-years. This is only an illustration of scale. The original C++ count includes memoized searches, whereas these certificates check the uncached search and prove the cached answer agrees. The five shallow examples give no reliable throughput estimate for very large, deeper or heavily cached rows. The 12,202-node memory failures are censored observations and give no completion time.

The indexed solver with packed prices completed the two one-node trials in 6.233 and 5.680 CPU seconds. The fused solver with packed prices used 3.052 and 2.335 CPU seconds respectively on the same inputs. The indexed direct checks reached the RSS ceiling at both 10-node rows, both 20-node rows and the 12,202-node row. Native array performance does not predict kernel reduction cost.

## Two further split checks

The two original 50-node checks in `larger/morekern.log` hit 1,750 MiB. Retrying with a 3,200 MiB threshold and a 210-second limit succeeded. Row 1134 at 18 plies used 69.445 CPU seconds and 2,889,036 KiB peak RSS. Row 4467 at 17 plies used 101.827 CPU seconds and 3,129,636 KiB. Each separate theorem checks the exact original answer on one input. They are outside the 14-row joint theorem and the five-case rate calculation. Recheck after building the helpers from this directory.

```sh
export LEAN_PATH="$PWD/../.build"
python3 verify.py --out build --helpers
export LEAN_PATH="$PWD/build:$LEAN_PATH"
lean -j1 -s 65536 -DwarningAsError=true larger/P18R1134.lean
lean -j1 -s 65536 -DwarningAsError=true larger/P17R4467.lean
```
