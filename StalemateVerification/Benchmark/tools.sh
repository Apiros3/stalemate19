#!/usr/bin/env bash
# Run from this directory. See README before starting full reruns.
set -eu
cd "$(dirname "$0")"
g++ -std=c++20 -O3 -msse4.2 -I ../Cpp/src timed.cpp -o timed
bash build.sh
head -n 6 expensive.txt > small
sed -n '7,11p' expensive.txt > heavy.txt
head -n -2 expensive.txt > moderate
tail -n 2 expensive.txt > largest
