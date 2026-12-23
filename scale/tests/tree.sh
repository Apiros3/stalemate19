#!/bin/bash
set -eu
cd "$(dirname "$0")"/..
args=(proofRef forestDemo --plan tests/empty.plan --root 9 0 0 0 0 3 --span 9 --empty)
python3 forest.py "${args[@]}" --emit
python3 forest.py "${args[@]}" --shard 0 2 --resume
python3 forest.py "${args[@]}" --shard 1 2 --resume
python3 forest.py "${args[@]}" --join-only
