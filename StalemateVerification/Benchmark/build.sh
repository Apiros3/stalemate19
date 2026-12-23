#!/usr/bin/env bash
set -eu
export LEAN_PATH="$PWD"
for mod in BitGeometry BitBoard BitSearch Bench; do
  if [ ! -e "$mod.o" ] || [ "$mod.lean" -nt "$mod.o" ] || [ "${changed:-0}" = 1 ]; then
    lean -j1 -DwarningAsError=true -o "$mod.olean" -c "$mod.c" "$mod.lean"
    leanc -O3 -c "$mod.c" -o "$mod.o"
    changed=1
  fi
done
leanc -O3 -o bitbench BitGeometry.o BitBoard.o BitSearch.o Bench.o
