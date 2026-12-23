#!/bin/bash
set -eu
cd "$(dirname "$0")"
d=$(realpath ../StalemateVerification/Benchmark)
export TMPDIR=$PWD LEAN_PATH=$PWD:$d
for name in Fast FastBench; do
  lean -j1 -s 131072 -DwarningAsError=true -c $name.c -o $name.olean $name.lean
done
leanc -O3 -DNDEBUG -march=x86-64-v3 -fno-semantic-interposition -flto -o fast "$d"/{BitGeometry,BitBoard,BitSearch}.c Fast.c FastBench.c
