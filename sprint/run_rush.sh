#!/usr/bin/env bash
# Source-only checker. No long computation unless explicitly selected.
set -euo pipefail
cd "$(dirname "$0")"
jobs=${JOBS:-10}
full=(python3 runner/forest.py runs/rush-full --credits runner/credits.txt --direct-batches 18 --jobs "$jobs")
build_checker() {
    lean --version | grep -F '4.19.0'
    python3 rbuild.py RushPlugin SprintFrontier RushTiming RushVectorTiming
    python3 runner/recheck.py
}
case "${1:-report}" in
  report) python3 rush/rush_report.py ;;
  bootstrap)
    (cd .. && JOBS="$jobs" bash run_checks.sh archive)
    build_checker ;;
  build) build_checker ;;
  calibrate) python3 rush/calibrate.py --jobs "$jobs" ;;
  demo) python3 runner/forest.py runs/rush-demo --root 11 1 0 6 0 2 2 1 --units 1 --jobs 1 --resume ;;
  batch18) python3 runner/forest.py runs/rush-batch18 --root 18 --units 24 --jobs "$jobs" --no-archive --resume ;;
  plan) "${full[@]}" --emit ;;
  full) "${full[@]}" --resume ;;
  *) echo 'Use report, bootstrap, build, calibrate, demo, batch18, plan or full' >&2;exit 2 ;;
esac
