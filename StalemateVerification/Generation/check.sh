#!/bin/bash
set -eu
d=$(dirname "$(realpath "$0")")
cd "$d"
export PATH="$d/../lean-4.19.0-linux/bin:$PATH" LEAN_PATH="${LEAN_PATH:-$d/../.build}:$d"
if [ "$#" -eq 0 ]; then
  set -- PostDistance PostWeighted PostFloor PostMetrics PostRates PostImprove PostGet PostInput PostJobs PostMoves PostBills PostRook PostReserve PostGuard PostPipeline
fi
for m in "$@"; do
  echo "Checking $m"
  lean -j1 -s 65536 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
