#!/usr/bin/env bash
set -euo pipefail
taskset -pc 0-3 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${2:-$here/../../..}" && pwd)
ev="$repo/docs/evidence"
lab=$(cd "$1" && pwd)
work="$lab/${3:-test}"
mkdir "$work"
inputs=()
for reader in local control; do
  for exe in library_reports_probe report_projection_probe read_table; do
    inputs+=(--input "$lab/$reader/bin/$exe")
  done
done
for file in "$ev/main-capacity-689-20261220/"{*.py,records.json.xz,discovery/check.py} \
    "$ev/project-discovery-693-20261220/"{trials.py,check.py,records.json.xz} \
    "$ev/segmented-positions-20261220/paired/"{runner,inputs}.py \
    "$ev/indexed-main-20261018/programs/argument/program.gpr" \
    "$repo/src/silver_"{io,arguments}.{ads,adb} "$repo/src/silver_"{output_libc,runtime}.ads; do
  inputs+=(--input "$file")
done
cd "$R"
python3 -B scripts/dev.py tool --task '#710' --jobs 4 --workspace "$work" \
  --input "$here/test.sh" --input "$here/compare_policy.py" --input "$repo/scripts/check_evidence.py" \
  --input "$ev/report-match-699-20261220/exercise.py" --input "$lab/direct" "${inputs[@]}" -- \
  python3 -B "$here/compare_policy.py" "$repo" "$lab" "$work"
