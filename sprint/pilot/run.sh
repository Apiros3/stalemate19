#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 sbuild.py SprintVectorTiming
run_group(){
    out/SprintVectorTiming "$2" hold/sample.txt "$1" >pilot/"$1".csv
}
run_group 2 32 & a=$!
run_group 3 128 & b=$!
(run_group 4 512 && run_group 5 1024 && run_group 6 1024) & c=$!
wait "$a"
wait "$b"
wait "$c"
