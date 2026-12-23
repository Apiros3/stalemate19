#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# This replaces timing records in the current copy.
python3 rush/batch.py rush/warm_strat strat/sample.txt 8357 "${JOBS:-4}"
python3 rush/batch.py rush/warm_hold hold/sample.txt 5250 "${JOBS:-4}"
bash rush/pilot/run.sh
python3 rush/pilot/check.py
python3 rush/rush_report.py
