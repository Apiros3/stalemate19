#!/usr/bin/env bash
# First build BitGeometry, BitBoard and BitSearch plus the Chess proof modules.
# Set LEAN_PATH to absolute paths containing those imports before running.
set -eu
cd "$(dirname "$0")"
mkdir -p rechecked
export LEAN_PATH="$PWD/rechecked:$LEAN_PATH"
for mod in BitNeed BitLayout BitCosts BitStart BitCut BitLayer BitMove BitVisit BitGate BitTraversal BitSimulation BitCached BitMemoDFS BitRun BitCriterion BitFileCheck
do
  echo "Checking $mod"
  lean -j1 -s 131072 -DwarningAsError=true -o "rechecked/$mod.olean" "$mod.lean"
done
