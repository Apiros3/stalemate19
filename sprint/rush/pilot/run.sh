#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."

run_group(){
    out/RushVectorTiming "$2" hold/sample.txt "$1" >rush/pilot/"$1".csv
}
run_group 2 32 & a=$!
run_group 3 128 & b=$!
(run_group 4 512 && run_group 5 1024 && run_group 6 1024) & c=$!
wait "$a"
wait "$b"
wait "$c"
