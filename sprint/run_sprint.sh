#!/usr/bin/env bash
# The default command reports recorded benchmarks. Computation is explicit.
set -euo pipefail
cd "$(dirname "$0")"
jobs=${JOBS:-16}
full=(python3 split/forest.py runs/full --credits credits.txt --direct-batches 18 --jobs "$jobs")
build_sprint() {
    lean --version | grep -F '4.19.0'
    python3 sbuild.py SprintPlugin SprintFrontier SprintTiming SprintEarlyTiming SprintVectorTiming
    python3 split/recheck.py
}
case "${1:-report}" in
  report) python3 report.py ;;
  bootstrap)
    (cd .. && JOBS="$jobs" bash run_checks.sh archive)
    build_sprint ;;
  build) build_sprint ;;
  demo) python3 split/forest.py runs/demo --root 11 1 0 6 0 2 2 1 --units 1 --jobs 1 --resume ;;
  batch18) python3 split/forest.py runs/batch18 --root 18 --units 42 --jobs "$jobs" --no-archive --resume ;;
  plan) "${full[@]}" --emit ;;
  full) "${full[@]}" --resume ;;
  *) echo 'Use report, bootstrap, build, demo, batch18, plan or full' >&2; exit 2 ;;
esac
