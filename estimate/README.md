# Coverage correction and runtime estimate

This supplement to Stalemate-Checker.zip supersedes its claim that the old coverage condition could still succeed. The original Lean proof for all 219,695 archived rows stands. The minimum remains open in this formalization.

## What changed

Lean proves `Ticket.cover Replay.odd Replay.even = false`. See [checked.log](checked.log). [Failure.lean](Failure.lean) identifies a particular valid generator seed and shows it fails the archive test. [Specific.lean](Specific.lean) proves the exact 18-ply row belongs to `generatedRows 18` and is absent from `Replay.even`.

The row assigns both the king and the stationary f1 bishop to square 5. The C++ generator rejects this overlap in the initialization of `rest` and the subsequent stationary-piece loop in StalemateVerification/Cpp/src/enumerate.cpp. The previous Lean coverage predicate required every emitted row, including impossible rows. This mismatch supplies no example of an earlier stalemate.

[DistinctCoverage.lean](DistinctCoverage.lean) proves it is safe to ignore rows with duplicate occupied squares using the distinctness of actual survivors. It proves the concrete collision by kernel reduction. [Repair.lean](Repair.lean) provides a separate, more general solution. An archive hit reuses the existing verified result. On a miss the checker runs the reference check, including audits. The theorem `Repair.finish` proves sufficiency assuming the revised traversal succeeds. [Result.lean](Result.lean) instantiates this theorem with the actual archive, verifies the missing row separately and checks the corrected traversal on the failing seed. Neither revised **global** test has been completed. The old forest runner still checks the old condition.

## Reproduction

Use Lean 4.19.0 on Linux. In the previous StalemateFast directory, the full archive build including both native plugins, Replay and ArchiveResult must be present. To build those dependencies from the previous package, run `bash run_checks.sh archive`. Extract this supplement's estimate directory into StalemateFast, then run the following there.

```sh
cd estimate
bash check.sh ..
python3 summary.py
```

The numerical proofs use native_decide and trust Lean's native compiler and runtime. The timing executable and timer.c are separate diagnostics. No proof depends on the timing code, extrapolated counts, or C++ timings.

## Runtime model

[projection.txt](projection.txt) records two extrapolations. The weighted estimates are 130.78 and 94.44 core-days. These are two sample projections, with no statistical guarantee. Full proof assembly, uneven scheduling and the costs of any unusually large unseen branches could raise the wall time.

For each batch, multiply its estimated pawn vector population by the number of qualifying assignments per sampled vector, then by the mean measured CPU time of completing one sampled assignment. Add the batch estimates and an approximate 14.33 hours for the earlier enumeration, extrapolated from previous shared-runner elapsed times. The population estimates in repeat/pop.csv come from the independent profiling counter using Lean-exported move tables. No later-stage time is assigned to batch 18 because its sample yielded no surviving assignments. The very small samples in several other batches and scarce promotions limit extrapolation.

The first projection uses 31,411 successful CPU timings based on the previous reservoir sample of 256 pawn vectors per batch. Assignment sampling uses approximately equally spaced midpoints after early cuts. It includes overlapping samples, so the timings need not represent distinct cases. The old membership-only run stopped in batch 11 after a failed check, recorded in c13.csv. All of that batch's old measurements are excluded. The successful rerun uses the verified fallback. For the second projection, 6,837 fresh fallback timings replace the six most expensive batches 1 through 6 using a second reservoir of 512 vectors per batch. The other batches are shared. For example, the batch 3 estimates alone differ by nearly 25 core-days. The full range of possible costs could be substantially wider.

The old successful samples time the ordinary archive-hit or early-rejection path, while the new samples also check missed rows. In both cases the timed work includes officer traversal, terminal evaluation, acceptance and archive lookups when triggered, after the initial screens. The diagnostic runs do not time full native proof generation. They may miss rare expensive fallback checks.

## Optional native timing commands

Run `python3 build_timing.py` here after the native build. CPU time is measured in nanoseconds with the process CPU clock on Linux. The old Timing command with group 13 stops at the known mismatch. The other groups are separate runs. Write output into a fresh directory to preserve the supplied measurements.

```bash
mkdir -p replay/repeat
for group in "4 1 0" "3 2" "5 7 8 9" "6 16 17 18" "13 12 11 10" "14 15"; do
  ./Timing 1750 $group > "replay/c${group%% *}.csv"
done
for b in 11 10 3 4 5 6; do ./Recheck 1957 "$b" > "replay/new$b.csv"; done
for b in 1 2 3 4 5 6; do ./Independent 1151 "$b" > "replay/repeat/b$b.csv"; done
```

The second reservoir is included in repeat/sample.txt. Its counter uses seed 923481. To regenerate it, follow the earlier value/Loader.md table export steps and run the supplied repeat/counts.cpp using the same table data.
