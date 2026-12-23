#!/usr/bin/env bash
set -euo pipefail
root="$(realpath "${1:-..}")"
cd "$(dirname "$0")"
export TMPDIR="$PWD"
export LEAN_PATH="$PWD:$root/value/loaderProof:$root/scale/proofAll:$root/rapid/out:$root/scale/out:$root/.extension:$root/.formal:$root/.checked:$root/StalemateVerification/.build"
for module in Failure Specific DistinctCoverage RepairedArchive Repair Result;do
  lean -j1 -s 131072 -DwarningAsError=true --plugin="$root/scale/out/TicketQuick.so" --plugin="$root/rapid/out/RapidSegments.so" -o "$module.olean" "$module.lean"
done
