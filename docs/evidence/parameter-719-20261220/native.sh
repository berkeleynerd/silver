#!/usr/bin/env bash
# Use an unused workspace on a configured Linux x86-64 installation.
set -euo pipefail
taskset -pc 4-7 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
base="$here/../native-positions-708-20261220"
python3 -B "$base/variant/prepare.py" "$1"
work=$(realpath "$1")
python3 -B "$base/refine.py" "$work"
cp "$here/../public-table-705-20261220/native/probe.gpr" "$work/"
grep -q 'function Procedure_Parameter_Step$' <(sed -n '9008p' "$work/src/silver_output_profile.adb")
cd "$R"
exec python3 -B scripts/dev.py tool --task '#719' --jobs 4 --workspace "$work" \
  --resource-reason "host's eight-CPU allocation" --input "$here/native.sh" \
  --input "$base/variant/prepare.py" --input "$base/refine.py" --input "$work/src" \
  --input "$work/proof" --input "$work/probe.gpr" --input "$work/changes.json" -- \
  gnatprove -P "$work/probe.gpr" -XSILVER_HOST=linux-x86_64 --subdirs=explore/parameter \
  --mode=all --report=all --warnings=error --checks-as-errors=on \
  --level=2 --prover=cvc5,z3,altergo --timeout=60 --memlimit=4000 \
  --limit-subp=silver_output_profile.adb:9008 -u silver_output_profile.adb
