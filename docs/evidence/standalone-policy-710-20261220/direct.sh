#!/usr/bin/env bash
set -euo pipefail
taskset -pc 3 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${2:-$here/../../..}" && pwd)
ev="$repo/docs/evidence"
mkdir "$1"
work=$(cd "$1" && pwd)
cd "$R"
python3 -B scripts/dev.py tool --task '#710' --jobs 1 --workspace "$work" \
  --input "$here/direct.py" --input "$here/direct.sh" \
  --input "$ev/project-discovery-693-20261220/trials.py" \
  --input "$ev/indexed-main-20261018/programs/argument/program.gpr" \
  --input "$ev/main-capacity-689-20261220/family.py" --input "$ev/main-capacity-689-20261220/collect.py" --input "$ev/main-capacity-689-20261220/measure.py" --input "$ev/main-capacity-689-20261220/observe.py" \
  --input "$repo/src/silver_io.ads" --input "$repo/src/silver_io.adb" --input "$repo/src/silver_arguments.ads" --input "$repo/src/silver_arguments.adb" \
  --input "$repo/src/silver_output_libc.ads" --input "$repo/src/silver_runtime.ads" -- \
  python3 -B "$here/direct.py" "$work" "$repo"
