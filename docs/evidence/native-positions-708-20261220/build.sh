#!/usr/bin/env bash
set -euo pipefail
taskset -pc 3 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/variant/prepare.py" "$1"
work=$(cd "$1" && pwd)
mains=(literals.adb)
case "$2" in
  initial) ;;
  refined) python3 -B "$here/refine.py" "$work"; mains+=(read_table.adb) ;;
  *) exit 2 ;;
esac
cp "$here/literals.adb" "$work/test/"
cd "$R"
python3 -B scripts/dev.py tool --task '#708' --jobs 1 --workspace "$work" \
 --input "$here/build.sh" --input "$here/variant/prepare.py" --input "$here/refine.py" \
 --input "$work/src" --input "$work/harness.gpr" --input "$work/test" \
 --input "$work/proof" --input "$work/changes.json" -- \
 gprbuild -P "$work/harness.gpr" -p -XSILVER_HOST=linux-x86_64 "${mains[@]}" \
 -cargs:Ada -fstack-usage -gnatR2s -gargs
