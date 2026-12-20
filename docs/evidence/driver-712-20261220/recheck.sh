#!/usr/bin/env bash
# Retain the exploratory run and select the driver in a fresh subdirectory.
set -euo pipefail
taskset -pc "$MASK" "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
work=$(realpath "$1")
root="$work/.silver/linux-x86_64"
cd "$R"
python3 -B scripts/dev.py tool --task '#712' --jobs "$JOBS" --workspace "$root" \
  --input "$here/recheck.sh" --input "$work/src" --input "$work/proof" --input "$root/generated" \
  --input "$work/silver.gpr" --resource-reason "host's eight-CPU allocation" -- \
  gnatprove -P "$work/silver.gpr" -XSILVER_HOST=linux-x86_64 --subdirs=explore/recheck \
  --mode=all --report=all --warnings=error --checks-as-errors=on \
  --level=2 --prover=cvc5,z3,altergo --timeout=60 --memlimit=4000 -u silver.adb
