#!/usr/bin/env bash
set -euo pipefail
packet=$(cd "$(dirname "$0")/.." && pwd)
bin=$(cd "$1/bin" && pwd)/read_table
mkdir "$2"
work=$(cd "$2" && pwd)
cd "$R"
ulimit -s 65536
taskset -c 4-7 python3 -B scripts/dev.py tool --task '#705' --jobs 4 \
  --workspace "$work" --input "$bin" --input "$packet/compare.py" \
  --input "$packet/native/test.sh" --input "$packet/../main-capacity-689-20261220/family.py" -- \
  python3 -B "$packet/compare.py" "$bin" "$work"
