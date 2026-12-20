#!/usr/bin/env bash
# Check remaining calls to the group and opening helpers on private sources.
set -euo pipefail
taskset -pc 2-3 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
base="$here/../native-positions-708-20261220"
work=$(realpath -m "$1")
case "$2" in
  relation) line=5494 ;;
  indexed)  line=2081 ;;
  call)     line=7651 ;;
  *) exit 2 ;;
esac
python3 -B "$here/copies.py" "$work" after proof
cd "$R"
exec python3 -B scripts/dev.py tool --task '#715' --jobs 2 --workspace "$work" \
  --input "$here/callers.sh" --input "$here/copies.py" --input "$base/variant/prepare.py" --input "$base/refine.py" \
  --input "$work/src" --input "$work/proof" --input "$work/probe.gpr" \
  --resource-reason "host's eight-CPU allocation" -- \
  gnatprove -P "$work/probe.gpr" -XSILVER_HOST=linux-x86_64 --subdirs=explore/groups \
  --mode=all --report=all --warnings=error --checks-as-errors=on \
  --level=2 --prover=cvc5,z3,altergo --timeout=60 --memlimit=4000 \
  --limit-subp="silver_output_profile.adb:$line" -u silver_output_profile.adb
