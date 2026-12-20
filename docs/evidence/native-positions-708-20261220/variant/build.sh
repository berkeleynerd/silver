#!/usr/bin/env bash
# R is the configured checkout hosting the managed Alire environment.
set -euo pipefail
taskset -pc 0-2 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
runner=$(cd "${R:?set R to the configured checkout}" && pwd)
python3 -B "$here/prepare.py" "$@"
work=$(cd "$1" && pwd)
cd "$runner"
python3 -B scripts/dev.py tool --task '#708' --jobs 3 \
  --workspace "$work" --input "$work/src" --input "$work/test" --input "$work/proof" \
  --input "$work/harness.gpr" --input "$work/changes.json" --input "$work/changes.diff" \
  --input "$here/build.sh" --input "$here/prepare.py" -- \
  gprbuild -P "$work/harness.gpr" -p -j3 -XSILVER_HOST=linux-x86_64 \
  -cargs:Ada -fstack-usage -gnatR2s -gargs
