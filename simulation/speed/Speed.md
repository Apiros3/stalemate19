# Coverage benchmarks

These measurements isolate stages of the Lean candidate generator. They do not establish that an archive covers every candidate. The equality proofs for the optimized enumeration are `Rapid.runAll_eq` and `Rapid.rapidWalk_eq`. Both use only `propext`, `Classical.choice` and `Quot.sound`. The timing programs are separate from the proofs.

## Method

Each batch contributes 256 pawn vectors from the supplied sample. Batches have very different population sizes, so none of these aggregate times is a full-run estimate. All timings were recorded on a shared runner. The CSV field `ns` is elapsed nanoseconds. Process timings in `.time` files include startup, sample selection and output.

The three Lean benchmark modules each define their own `main`. Build separate executables with Lean 4.19 and native optimization `-O3`. Run from a directory with `../../value/census/sample.txt` pointing to the supplied sample. Keep `report2.csv` in the working directory for the second and third programs.

## Early enumeration

The four modes of RapidProfile used the same 4,864 input vectors. Each mode includes a warm-up outside the reported batch times.

| CSV | What the count measures | Sum |
|---|---|---:|
| report1.csv | Eligible king and castling choices checked with a successful callback | 414,105 |
| report0.csv | Choices passing the common budget screen | 292,036 |
| report2.csv | Officer assignments passing the ordinary cuts or eligible for promotion expansion | 7,339,823 |
| report4.csv | Input vectors successfully processed with runAll and a successful callback | 4,864 |

The second and third programs independently check each batch's assignment count against report2.csv before subsampling. They order the surviving assignments as generated. For each batch they choose a stride equal to the rounded-up ratio of survivors to the sample limit, at least one, and select a midpoint in each stride. No promotion assignment survived in the measured vectors. The sample provides little evidence about promotion costs.

## Officer traversal

RapidPulse mode 0 counted 165,419 recursion nodes and 50,726 calls to the terminal callback across 7,162 sampled assignments. Of those assignments 1,326 reached at least one terminal call. No assignment reached the diagnostic cap of 20,000 nodes.

Modes 1 and 2 used the same 687 assignments in batches 3 through 9. They execute the production traversal with a callback that always succeeds. Their node column is a success marker and their other diagnostic counts are unused. There is no traversal cap in these two modes.

| Traversal | Sum of timed calls | Median per assignment | Whole-process user CPU |
|---|---:|---:|---:|
| Cached predicates, pulse1.csv | 38.874 s | 1.429 ms | 34.385 s |
| Bitboards, pulse2.csv | 0.656 s | 0.077 ms | 3.823 s |

These ratios describe officer traversal only. Real terminal checks, proposal acceptance and archive queries are excluded.

## Terminal stage

RapidTail used those same 687 assignments with a diagnostic cap of 32 leaves or 20,000 nodes per assignment. Thirteen assignments reached the leaf limit. Both modes counted 7,053 visited nodes, 1,874 terminal calls and 152 elements of the end-position lists. Mode 2 also counted 16 proposed rows in each parity window, before acceptance tests and archive queries. Counts may include duplicates.

## Reproduction commands

```sh
./RapidProfile 0 256 0 18 > report0.csv
./RapidProfile 2 256 0 18 > report2.csv
./RapidProfile 1 256 0 18 > report1.csv
./RapidProfile 4 256 0 18 > report4.csv

./RapidPulse 0 500 0 18 > pulse0.csv
./RapidPulse 2 128 3 9 > pulse2.csv
./RapidPulse 1 128 3 9 > pulse1.csv

./RapidTail 1 128 3 9 > tail1.csv
./RapidTail 2 128 3 9 > tail2.csv
```

The process timings are listed in command order within each program's timing file.
