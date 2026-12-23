#!/usr/bin/env bash
# Dependencies in LEAN_PATH include the compiled 19 baseline modules
# and the simulation modules ProbeMatch, ProbePath and ProbePre.
set -euo pipefail
cd "$(dirname "$0")"
dest=$(mktemp -d "$PWD/.attack_XXXXXX")
trap 'rm -rf "$dest"' EXIT
export LEAN_PATH="$dest:$LEAN_PATH" TMPDIR="$dest"
modules=(IdentityPop IdentityCount IdentityEP IdentityBits IdentityFlags IdentityOwed
         KindViews KindPaint KindMasks KindReach StrikeRows StrikeTable StrikeScan
         StrikeKing StrikeMath StrikeRender StrikeLocal StrikeMatch StrikeAfter
         RayBase Ray0 Ray1 Ray2 Ray3 Ray4 Ray5 Ray6 Ray7 StrikeRays
         StrikeProof StrikeAttack StrikePost)
for f in "${modules[@]}"; do
    echo "Checking $f"
    lean -s 131072 -j1 -DwarningAsError=true -o "$dest/$f.olean" "$f.lean"
done
echo "${#modules[@]} attack and interpretation modules checked."
