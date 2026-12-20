#!/usr/bin/env bash
# R is the configured Linux checkout. Use an empty workspace.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
run=$(cd "$1" && pwd)
cp -r "$here/src" "$here/probe.gpr" "$run/"
cp "$here/../../report-match-699-20261220/native/src/"spelling.ad[bs] "$run/src/"
cd "$R"
ulimit -s 65536
taskset -c 4-7 python3 -B scripts/dev.py tool --task '#702' --jobs 4 \
  --resource-reason "host's eight-CPU allocation" \
  --workspace "$run/obj" --input "$run/src" --input "$run/probe.gpr" -- \
  gnatprove -P "$run/probe.gpr" --subdirs=explore/reader -U \
  --mode=all --report=all --warnings=error --checks-as-errors=on \
  --level=2 --timeout=60 --memlimit=4000 --no-loop-unrolling \
  --no-inlining --steps=100000
