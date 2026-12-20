#!/usr/bin/env bash
set -euo pipefail
taskset -pc 4-7 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
work=$(realpath "$1")
root="$work/.silver/linux-x86_64"
case $2 in
  snapshot) select=(--limit-subp=silver.adb:63) ;;
  driver) select=() ;;
  *) exit 2 ;;
esac
cd "$R"
python3 -B scripts/dev.py tool --task '#712' --jobs 4 --workspace "$root" \
  --input "$here/prove.sh" --input "$work/src" --input "$work/proof" --input "$root/generated" \
  --input "$work/silver.gpr" --resource-reason "host's eight-CPU allocation" -- \
  gnatprove -P "$work/silver.gpr" -XSILVER_HOST=linux-x86_64 --subdirs="explore/$2" \
  --mode=all --report=all --warnings=error --checks-as-errors=on \
  --level=2 --timeout=60 --memlimit=4000 --steps=100000 --no-loop-unrolling --no-inlining \
  "${select[@]}" -u silver.adb
