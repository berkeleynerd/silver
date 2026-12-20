#!/usr/bin/env bash
# Separate experiment. Keep the first, failed proof available for comparison.
set -euo pipefail
taskset -pc 4-7 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/variant/prepare.py" "$1"
work=$(cd "$1" && pwd)
python3 -B "$here/refine.py" "$work"
cp "$here/../public-table-705-20261220/native/probe.gpr" "$work/"
cd "$R"
options=(--task '#708' --jobs 4 --resource-reason "host's eight-CPU allocation"
 --workspace "$work/obj" --input "$here/refined.sh" --input "$here/refine.py"
 --input "$here/variant/prepare.py" --input "$work/src"
 --input "$work/probe.gpr" --input "$work/proof" --input "$work/changes.json")
case "$2" in
  units) scope=(-u silver_output_lexical.adb silver_procedure_bindings.adb) ;;
  caller) scope=(--limit-subp=silver_output_profile.adb:680 -u silver_output_profile.adb) ;;
  *) exit 2 ;;
esac
python3 -B scripts/dev.py tool "${options[@]}" -- \
 gnatprove -P "$work/probe.gpr" -XSILVER_HOST=linux-x86_64 --subdirs=explore/positions \
 --mode=all --report=all --warnings=error --checks-as-errors=on \
 --level=2 --timeout=60 --memlimit=4000 --steps=100000 --no-loop-unrolling --no-inlining \
 "${scope[@]}"
