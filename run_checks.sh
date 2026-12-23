#!/usr/bin/env bash
# Build the proofs, then run a local demonstration or the entire archived search.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-pilot}
jobs=${JOBS:-2}
case "$mode" in
  pilot|archive) ;;
  *) echo 'Usage: bash run_checks.sh [pilot|archive]' >&2; exit 2 ;;
esac
lean --version | grep -F '4.19.0'
python3 StalemateVerification/check.py --jobs "$jobs" --keep
python3 check_new.py "$jobs"
python3 check_formal.py "$jobs"
python3 check_extension.py "$jobs"
python3 scale/build.py "$jobs"
python3 rapid/build_speed.py
python3 scale/samples.py --full
python3 scale/bench.py smoke
if [[ $mode = archive ]]; then
  proof=scale/proofAll
  loader=value/loaderProof
  cov=scale/archiveCoverage
  python3 scale/certify.py bitboard scale/inputs/full17.txt scale/inputs/full18.txt "$proof" --jobs "$jobs" --size 1024 --resume
else
  proof=scale/proofPrefix
  loader=value/pilotTables
  cov=scale/prefixCoverage
  python3 scale/certify.py bitboard scale/tests/prefix17.txt scale/tests/prefix18.txt "$proof" --jobs "$jobs" --size 64 --resume
fi
python3 value/certTables.py --proof "$proof" --out "$loader"
python3 scale/finalize.py --proof "$proof" --loader "$loader"
python3 scale/coverage.py "$proof" "$cov" --root 8 0 7 6 14 0 17 21 --width 19 --span 19 --rapid --jobs 1
python3 scale/forest.py "$proof" scale/forestLarge --plan scale/tests/expanded.plan --root 9 0 0 0 --span 12 --jobs "$jobs" --empty
echo "Completed $mode replay and two local coverage checks. Global coverage remains open."
if [[ $mode = archive ]]; then
  export LEAN_PATH="$PWD/value/loaderProof:$PWD/scale/proofAll:$PWD/scale/forestLarge:$PWD/scale/archiveCoverage:$PWD/.extension:$PWD/.formal:$PWD/.checked:$PWD/StalemateVerification/.build"
  cd Results/inspect
  lean -s 131072 -j1 -DwarningAsError=true Inspect.lean
fi
