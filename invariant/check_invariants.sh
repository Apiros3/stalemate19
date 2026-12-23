#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dest=$(mktemp -d "$PWD/.run_XXXXXX")
trap 'rm -rf "$dest"' EXIT
export LEAN_PATH="$dest:$LEAN_PATH" TMPDIR="$dest"
for f in LineCore LineStage LineBytes LinePaid LinePaint LineMasks LineGeo LineWhole LineIssue LineRights LineEP LineInvariant GeoStep GeoDecomp GeoFold GeoTrack GeoBetween GeoRule GeoApply; do
    echo "Checking $f"
    lean -s 131072 -j1 -DwarningAsError=true -o "$dest/$f.olean" "$f.lean"
done
echo "19 invariant modules checked."
