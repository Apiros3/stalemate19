#!/usr/bin/env bash
# Run in a disposable copy. This replaces the timing CSVs and pilot proofs.
set -euo pipefail
cd "$(dirname "$0")"
jobs=${JOBS:-6}
python3 sbuild.py SprintTiming SprintEarlyTiming SprintVectorTiming
for group in strat hold; do
    (cd "$group"
     g++ -std=c++17 -O3 -mpopcnt counts.cpp -o counts
     ./counts < ../strat/tables > pop.csv)
done
cmp strat/pop.csv hold/pop.csv
for a in '0 1 2 3 4' '5 6 7 8 9' '10 11 12 13 14 15 16 17 18' '24 25 26 27 28 34 35 36 37'; do
    out/SprintEarlyTiming strat/sample.txt $a >"strat/early${a%% *}.csv"
done
python3 batch.py v4 hold/sample.txt 5250 "$jobs"
python3 batch.py strat/v4 strat/sample.txt 8357 "$jobs"
bash paired/run.sh
bash pilot/run.sh
python3 pilot/check.py
python3 report.py
