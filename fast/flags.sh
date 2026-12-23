#!/bin/bash
set -e
cd "$(dirname "$0")"
export TMPDIR=$PWD
d=../StalemateVerification/Benchmark
leanc -O3 -DNDEBUG -march=x86-64-v3 -fno-semantic-interposition -flto -o flags "$d"/{Bench,BitSearch,BitGeometry,BitBoard}.c
