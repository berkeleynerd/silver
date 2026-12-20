#!/usr/bin/env bash
# Proof diagnostic over the private source domain and the existing metadata pool.
set -euo pipefail
taskset -pc 4-7 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
python3 -B "$here/variant/prepare.py" "$1"
work=$(cd "$1" && pwd)
cp "$here/../public-table-705-20261220/native/probe.gpr" "$work/"
cd "$R"
python3 -B scripts/dev.py tool --task '#708' --jobs 4 \
 --resource-reason "host's eight-CPU allocation" --workspace "$work/obj" \
 --input "$here/prove.sh" --input "$here/variant/prepare.py" --input "$work/src" \
 --input "$work/probe.gpr" --input "$work/proof" --input "$work/changes.json" -- \
 gnatprove -P "$work/probe.gpr" -XSILVER_HOST=linux-x86_64 --subdirs=explore/positions \
 --mode=all --report=all --warnings=error --checks-as-errors=on \
 --level=2 --timeout=60 --memlimit=4000 --steps=100000 --no-loop-unrolling --no-inlining \
 -u silver_output_lexical.adb silver_procedure_bindings.adb
