#!/usr/bin/env bash
# Use a fresh test directory and the unmodified output of build.sh.
set -euo pipefail
packet=$(cd "$(dirname "$0")/.." && pwd)
repo=$(cd "$packet/../../.." && pwd)
evidence="$repo/docs/evidence"
paired="$evidence/segmented-positions-20261220/paired"
bin=$(cd "$1/bin" && pwd)
mkdir "$2"
work=$(cd "$2" && pwd)
cd "$R"
ulimit -s 65536
taskset -c 4-7 python3 -B scripts/dev.py tool --task '#702' --jobs 4 \
  --workspace "$work" --input "$bin" --input "$packet/compare.py" --input "$packet/native/test.sh" \
  --input "$evidence/main-capacity-689-20261220" --input "$evidence/project-discovery-693-20261220" \
  --input "$paired/runner.py" --input "$paired/inputs.py" \
  --input "$evidence/indexed-main-20261018/programs/argument/program.gpr" \
  --input "$evidence/report-match-699-20261220" --input "$repo/scripts" --input "$repo/src" -- \
  python3 -B "$packet/compare.py" "$bin" "$work"
