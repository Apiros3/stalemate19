#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR=$PWD
src=../StalemateVerification/Cpp/src
sed '/^   pot.build(target,kind,nreq,groups,castle,spareAll);/d' "$src/search.cpp" >search.cpp
test "$(wc -l <search.cpp)" -eq "$(( $(wc -l <"$src/search.cpp") - 1 ))"
g++ -std=c++20 -O3 -DNDEBUG -march=x86-64-v3 -I "$src" reference.cpp -o reference
