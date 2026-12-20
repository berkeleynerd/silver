#!/usr/bin/env bash
set -euo pipefail
taskset -pc 4-7 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${3:-$here/../../..}" && pwd)
reader="$repo/docs/evidence/native-positions-708-20261220"
variant=local
if [[ $2 = control ]]; then variant=control; fi
python3 -B "$here/materialize.py" "$repo" "$1" "$variant"
work=$(cd "$1" && pwd)
cd "$R"
options=(--task '#710' --jobs 4 --workspace "$work/obj" --input "$work/src"
 --input "$work/test" --input "$work/proof" --input "$work/harness.gpr" --input "$work/probe.gpr"
 --input "$here/native.sh" --input "$here/materialize.py" --input "$reader/variant/prepare.py"
 --input "$reader/refine.py")
case "$2" in
  local|control)
    python3 -B scripts/dev.py tool "${options[@]}" -- \
      gprbuild -P "$work/harness.gpr" -p -XSILVER_HOST=linux-x86_64 \
      library_reports_probe.adb report_projection_probe.adb read_table.adb
    exit ;;
  lookup) range="1595:1647" ;;
  raw) range="4078:4099" ;;
  mixed) range="5898:5921" ;;
  *) exit 2 ;;
esac
python3 -B scripts/dev.py tool "${options[@]}" --resource-reason "host's eight-CPU allocation" -- \
 gnatprove -P "$work/probe.gpr" -XSILVER_HOST=linux-x86_64 --subdirs=explore/names \
 --mode=all --report=all --warnings=error --checks-as-errors=on \
 --level=2 --timeout=60 --memlimit=4000 --steps=100000 --no-loop-unrolling --no-inlining \
 --limit-region="silver_library_reports.adb:$range" -u silver_library_reports.adb
