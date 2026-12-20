#!/usr/bin/env bash
# Use a fresh private copy for each subprogram.
set -euo pipefail
taskset -pc 2-3 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
base="$here/../native-positions-708-20261220"
work=$(realpath -m "$1")
mode=$2
scope=$3
opts=(--task '#715' --jobs 2 --workspace "$work" --input "$here/focus.sh")
python3 -B "$here/copies.py" "$work" "$mode" "$scope"
opts+=(--input "$here/copies.py" --input "$base/variant/prepare.py" --input "$base/refine.py"
       --input "$work/src" --input "$work/proof" --input "$work/probe.gpr")
cd "$R"
case "$scope" in
  model)      source=silver_scalar_expressions.adb; line=230 ;;
  openings)   source=silver_scalar_expressions.adb; line=235 ;;
  mark)       source=silver_output_profile.adb; line=805 ;;
  markmodel)  source=silver_output_profile.adb; line=856 ;;
  groups)     source=silver_output_profile.adb; line=865 ;;
  group)      source=silver_output_profile.adb; line=1934 ;;
  expression) source=silver_output_profile.adb; line=2606 ;;
  tail)       source=silver_output_profile.adb; line=2695 ;;
  at)         source=silver_output_profile.adb; line=2762 ;;
  *) exit 2 ;;
esac
exec python3 -B scripts/dev.py tool "${opts[@]}" --resource-reason "host's eight-CPU allocation" -- \
  gnatprove -P "$work/probe.gpr" -XSILVER_HOST=linux-x86_64 --subdirs=explore/groups \
  --mode=all --report=all --warnings=error --checks-as-errors=on \
  --level=2 --prover=cvc5,z3,altergo --timeout=60 --memlimit=4000 \
  --limit-subp="$source:$line" -u "$source"
