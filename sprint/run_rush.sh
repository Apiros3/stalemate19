#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
jobs=${JOBS:-6}
full=(python3 runner/forest.py runs/rush-full --credits runner/credits.txt --direct-batches 18 --jobs "$jobs")

case "${1:-}" in
  bootstrap)
    lean --version | grep -F '4.19.0'
    (
      cd ..
      python3 StalemateVerification/check.py --jobs "$jobs"
      python3 check_new.py "$jobs"
      python3 check_formal.py "$jobs"
      python3 check_extension.py "$jobs"
      python3 scale/build.py "$jobs"
      python3 scale/certify.py bitboard scale/inputs/full17.txt scale/inputs/full18.txt \
        scale/proofAll --jobs "$jobs" --size 1024 --resume
      python3 value/certTables.py
      python3 scale/finalize.py
    )
    python3 rbuild.py RushPlugin SprintFrontier
    python3 runner/recheck.py ;;
  plan) "${full[@]}" --emit ;;
  full) "${full[@]}" --resume ;;
  check)
    export LEAN_PATH="runner/proof:out:../rapid/out:../scale/out:../.extension:../.formal:../.checked:../StalemateVerification/.build:../value/loaderProof:../scale/proofAll:runs/rush-full"
    lean -j1 -DwarningAsError=true results/rush/full-2026-12-23/CheckResult.lean ;;
  *) echo 'Usage: bash sprint/run_rush.sh {bootstrap|plan|full|check}' >&2; exit 2 ;;
esac
