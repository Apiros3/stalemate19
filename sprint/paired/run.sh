#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
out/SprintTiming 1750 paired/initial.txt 0 1 8 9 >paired/a0.csv & a=$!
out/SprintTiming 1750 paired/initial.txt 2 3 4 5 6 7 12 13 14 15 16 17 >paired/a2.csv & b=$!
out/SprintTiming 1957 paired/initial.txt 3 4 5 6 10 11 >paired/n.csv & c=$!
out/SprintTiming 1151 paired/repeat.txt 1 2 3 4 5 6 >paired/r.csv & d=$!
wait "$a";wait "$b";wait "$c";wait "$d"
