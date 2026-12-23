# Timing the recursive search

Run commands from this directory on a working copy. Reruns may replace logs. Python 3.10+, Linux, g++ with C++20 and SSE4.2, Lean and leanc 4.19.0 are required for the full set. All row numbers in source archives are one-based. Native outcomes are measurements, not proofs of the corresponding Lean propositions.

## Inspect the saved runs

```sh
python3 evidence.py
python3 estimate.py
python3 victim_sample.py report
```

The C++ control includes the original solver in timed.cpp. The measured search starts after setup in each Lean DFS driver. The stratified CPU measurements include file loading and process startup. They exclude the preceding C++ export of proposals. The bitboard logs give plies, row, cache flag, promotion retry, status (0 negative, 1 positive, 2 cutoff), visits, setup nanoseconds and search nanoseconds. A line in the indexed logs gives plies, row, variant or cache flag, answer or status, visits and elapsed nanoseconds. The JSON summaries use seconds.

## Fresh C++ replay and native bitboard controls

```sh
bash tools.sh
python3 prepare.py
python3 replay.py 4
./bitbench moderate >finalcontrols.log
python3 measure.py
python3 stratify.py 2
python3 bulk.py 4
```

The fresh pass uses a 1,500,000-node cutoff at 18 plies and a restart with a 32,768-entry table. The historical counts in nodes17.txt.gz and nodes18.txt.gz sum to 13,882,253,457. They omit discarded passes and use a different retry schedule on 564 rows. The fresh completed passes used 12,140,800,915 visits, with a further 3,135,000,000 visits discarded. All projections use this fresh workload. The broad run covers the entire 17-ply file and every 18-ply row with at most 10,000 visits in the completed pass. The counts in evidence.py combine it with the controls and stratified tests, removing overlaps.

The Lean bitboard program uses byte arrays, 64-bit attack masks, CRC32C slot selection and direct replacement with full keys. It follows the same DFS rules. The general proof in IndexedDFS does not cover this representation. The largest two inputs were rows 137396 and 40142 at 18 plies. Both included a cutoff, then a full cached run. The second was held out of the stratified estimate.

Stratification uses historical visit bands within each file, seed 1952, and the largest example in the band over 100 million. For bands through 1,000 visits, estimate.py scales CPU seconds by population divided by sample size. For larger bands it scales by the corresponding fresh node volumes. The 657 rows cover 277,602,849 visits. Applying the fastest and slowest mean rates among bands timed for over a million visits to the entire population gives 9.91 to 12.39 CPU hours. This sensitivity check has no statistical confidence level. The top bands have very few measured cases.

## Indexed model and actual numerical audit

First run `python3 check.py --keep --jobs 4` in the parent directory. Use `bash tools.sh` here to create the small control inputs. Build from a fresh copy if imports change.

```sh
python3 build_models.py 3
./modelbench small >model3.log
./heavy heavy.txt >heavy.log
./restartbench restarts.txt >restart.log
./restartbench cachemore.txt >cachemore.log
python3 build_extra.py VictimAuditRun 4 fullvictim
./fullvictim ../Audit/prices.txt 32 >victim32.log
python3 victim_sample.py 4
```

The paired comparison uses six negative calls totaling 24,102 nodes per variant, with the original, fused and indexed model in that order. The 16.45-fold ratio concerns those calls only. For the projection each phase has its own measured rate.

| Phase | Measured visits | Measured elapsed seconds | Full visits |
| --- | ---: | ---: | ---: |
| Ordinary, four larger negatives | 1,204,470 | 68.67 | 4,338,549,635 |
| Interrupted, two controls | 3,000,000 | 210.55 | 3,135,000,000 |
| Cached, four controls | 4,522,706 | 557.36 | 7,802,251,280 |

These timings reflect shared machine load. The estimate is particularly sensitive to the cached sample. It omits per-file preparation, kernel checking and fixed costs on cheap records. The 19-ply positive control is excluded from the projection. The executable inputs and outputs are checked against the C++ exports, while the general equivalence proof is in the main Lean sources.

The numerical checker uses a fresh export of bids and proposals, recomputes the victim and wall arrays in Lean, compares them square by square and runs the audit. It projects by row counts within the same strata. Both interpretations of all 28 ambiguous rows form a separate test outside the estimate. The sentinel and unaffordable branch are outside the sampled controls. A native run over this sample cannot discharge the all-rows hypothesis.
