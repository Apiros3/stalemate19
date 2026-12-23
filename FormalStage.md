# Shortest stalemate in chess | Lean 4.19.0

**The reference proof has been reduced to one closed computation. The numerical premise is still open.** An explicit 19-ply game has been proved in Lean. This package does not prove that earlier stalemate is impossible.

The new theorem in [ScanCertificate.lean](Formal/Generator/ScanCertificate.lean) is

```lean
Chess.Generator.Scan.minimum (h : certificate = true) : Chess.LeastStalemate 19
```

The generator, cover tests, assignment proposals, price audits and recursive search are defined in Lean. This route has no C++ input. In particular, the archive and its historical outcomes are absent from the theorem. The missing equality is a very large calculation. A `true` result must be certified in Lean before applying the theorem.

[Proof.md](Formal/Proof.md) explains the argument. [status.log](Formal/Results/status.log) shows the exact theorem signatures and their axiom dependencies. The main implication and the candidate coverage theorem use only `propext`, `Classical.choice` and `Quot.sound`. The positive witness `Chess.upper` uses no axioms.

## What changed

| Component | Result |
|---|---|
| Generator/ScanRows | `exhaustive_both` proves retention of every necessary normalized row in the two Lean-generated lists. |
| Capture and Match | The capture bounds, four weighted cover tests and distinct victim payments have proofs. See [Matching.md](Formal/Match/Matching.md). |
| Generator/ScanPotential and ScanCertificate | The proposed prices are generated in Lean. A mandatory numerical audit and the indexed recursive search together suffice. |
| Generator/ScanCombined and ScanSplit | Both windows share enumeration. Results may be assembled from 19 batches or their automatically derived children. |
| Generator/ScanBridge | The accelerated route still requires `GeometryRule`, `Simulates 17`, `Simulates 18` and a successful computation. See [FastProof.md](Formal/Bitboard/FastProof.md) and [Representation.md](Formal/Setup/Representation.md). |
| Generator/ScanCertificate, archive option | `from_archive` still requires checking containment and verifying every archived row. No assumption identifies the C++ files with the generated lists. |

The 274 original modules, 51 extension modules and 75 current modules all passed their builds. Logs are under Formal/Results. The earlier project description and benchmark projections are preserved in [Previous.md](Previous.md). This README supersedes its statements of outstanding obligations and replay coverage.

## Build and inspect

Use Lean 4.19.0 and Python 3.10 or later. Run in this directory. For shell scripts use Bash. Preserve the first two build products until all checks are complete.

```bash
sha256sum --quiet -c SHA256SUMS
python3 StalemateVerification/check.py --jobs 4 --keep
python3 check_new.py 4
python3 check_formal.py 3
python3 replay/validate_replay.py
export LEAN_PATH="$PWD/.formal:$PWD/.checked:$PWD/StalemateVerification/.build"
cd Formal/Tests
lean -s 131072 -j1 -DwarningAsError=true Status.lean
lean -s 131072 -j1 -DwarningAsError=true KernelLeaf.lean
lean -s 131072 -j1 -DwarningAsError=true KernelSlice.lean
lean -s 131072 -j1 -DwarningAsError=true KernelDFS.lean
lean -s 131072 -j1 -DwarningAsError=true --run RunShard.lean list
lean -s 131072 -j1 -DwarningAsError=true --run RunShard.lean show 9 0 0 0 0 0 3
```

The runner uses zero-based indices. The first number selects a batch. The remaining numbers choose child positions in order. Replace `show` with `check` to run both windows on the specified subtree, or supply `all` alone for the full traversal. These are runtime checks. For formal assembly, use `Split.gather` and `Split.complete`. The latter requires every index of the actual batch list. Every missing child leaves a proof obligation.

Even the number of branches before officer recursion is large. The C++ instrumentation in [Weighted](Formal/Tests/Weighted/README.md) counted 323,029,354 pawn vectors and 2,455,082,914 affordable king placements. These counts illustrate cost. They do not prove the cardinality of the Lean lists. There is no measured full reference-certificate time.

## Reproduced controls

KernelLeaf proves a complete leaf with one generated pawn vector by `decide +kernel`. The prefix is in batch 9 and has one pending promotion. It exercises the early guards. It does not imply that the recursive solver is called for that leaf.

KernelSlice checks a separate subtree comprising 47 pawn vectors for both windows by kernel reduction. The two early-guard tests are small pieces of batch 9. The theorem in ScanStructural.lean proves that each subtree and the entire reference certificate are also expressible with the structurally recursive indexed evaluator. This helps kernel reduction because the evaluator avoids unfolding the interrupted pass.

KernelDFS checks the negative result of the recursive search on rows 17/41, 17/384, 18/608 and 18/634 with their supplied C++ proposals. The proof uses the equality of the indexed evaluators and direct kernel reduction. It took about 55 CPU seconds for these four very small cases. See [kernelDFS.log](Formal/Results/kernelDFS.log). These results concern the search answer only. They cannot replace a numerical audit. A direct kernel attempt at the combined check on 18/608 failed to reduce. A separate attempt with its supplied prices and the audit reached the test process memory limit of about 5 GiB. Those failed experiments supply no theorems.

The following optional checks are separate from the main proof. Run these in Formal/Tests with LEAN_PATH set as above.

```bash
lean -s 131072 -j1 -DwarningAsError=true ScanExamples.lean
lean -s 131072 -j1 -DwarningAsError=true --run WitnessRun.lean controls.txt
lean -s 131072 -j1 -DwarningAsError=true --run PriceReplay.lean prices.txt
lean -s 131072 -j1 -DwarningAsError=true CheckGeometry.lean
lean -s 131072 -j1 -DwarningAsError=true NativeExamples.lean
lean -s 131072 -j1 -DwarningAsError=true NativeSlice.lean
```

* The witness run reconstructs records 17/41, 17/384, 18/608 and 18/634 using their target fields to restrict a diagnostic traversal. `Witness.member` proves the resulting inclusion. The unrestricted traversal uses no such restriction. ScanExamples verifies each row with the self-contained checker.
* Four further records matched all 384 proposed prices and the base value in each record. All four audits passed. The optional weighted tests compare 19,200 clipped capture prices over 15 examples.
* NativeExamples proves membership, numerical audit and negative modeled search on the four witness rows. NativeSlice checks one complete subtree of 80 pawn vectors. Both files use `native_decide` and therefore trust `Lean.ofReduceBool`. Neither is imported by the main proof.

## Native search replay

[complete.log](replay/complete.log) records the reconciliation against the earlier C++ benchmark. All final outcomes were negative and all pass counts matched.

| Window | Distinct archive indices | Native calls | Interrupted passes | Total node visits |
|---|---:|---:|---:|---:|
| 17 | 29,825 | 29,825 | 0 | 165,268,977 |
| 18 | 189,870 | 191,988 | 2,090 | 15,110,531,938 |
| Both | 219,695 | 221,813 | 2,090 | 15,275,800,915 |

The new 29,404 high-cost rows consumed 9,487.38 Lean process CPU seconds. The earlier broad sample consumed 216.38. Together they took about 2 h 42 min of CPU time. The earlier C++ row timings totaled 2,016.43 seconds, giving a rough ratio of 4.81× across separate runs. The timed regions differ. Lean process time includes setup, parsing and logging but excludes the external generation of proposals. These values are not wall time or an estimate for full formal verification.

The original broad sample and the new high-cost run are disjoint. The replay includes cutoff passes, cached restarts and 28 promotion retries. Each native call uses C++ price proposals. The recorded expected status and visit count are checked after the Lean call. For the new high-cost band the exporter uses the archived C++ pass decisions and counts to schedule the comparisons. The Lean executable checks the actual cutoff before accepting a restart. This comparison does not check coverage of the files, certify the prices or establish the remaining simulation lemmas.

For a fresh replay on Linux x86-64-v3 with g++ supporting C++20, use a separate extracted copy of the package. From its root run

```bash
bash StalemateVerification/Benchmark/tools.sh
bash fast/build.sh
(cd fast && python3 broad.py 8 > broad.log)
mkdir old-replay
mv replay/part*.gz replay/part*.json old-replay/
python3 replay/recheck.py 8
python3 replay/validate_replay.py
```

The new replay script resumes completed parts if their files are present. Validation reads the included logs without rebuilding a binary. The archived numerical results are evidence for the optimizer, independent of the kernel proof of the reference implication.
