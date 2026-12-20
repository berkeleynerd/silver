#!/usr/bin/env bash
# Skip unselected routines at translation, instead of producing partial sessions for the whole unit.
set -euo pipefail
taskset -pc 0-3 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${3:-$here/../../..}" && pwd)
reader="$repo/docs/evidence/native-positions-708-20261220"
case "$2" in
  spelling) line=4078 ;;
  raw) line=4086 ;;
  mixed) line=5898 ;;
  *) exit 2 ;;
esac
python3 -B "$here/materialize.py" "$repo" "$1" local
work=$(cd "$1" && pwd)
cd "$R"
python3 -B scripts/dev.py tool --task '#710' --jobs 4 --workspace "$work/obj" \
 --input "$work/src" --input "$work/proof" --input "$work/probe.gpr" \
 --input "$here/focused.sh" --input "$here/materialize.py" --input "$reader/variant/prepare.py" \
 --input "$reader/refine.py" --resource-reason "host's eight-CPU allocation" -- \
 gnatprove -P "$work/probe.gpr" -XSILVER_HOST=linux-x86_64 --subdirs=explore/names \
 --mode=all --report=all --warnings=error --checks-as-errors=on \
 --level=2 --timeout=60 --memlimit=4000 --steps=100000 --no-loop-unrolling --no-inlining \
 --limit-subp="silver_library_reports.adb:$line" -u silver_library_reports.adb
