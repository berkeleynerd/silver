#!/usr/bin/env bash
set -euo pipefail
taskset -pc 3 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
lab=$(cd "$1" && pwd)
work="$lab/test"
mkdir "$work"
args=("$lab/variant-lab/control/bin/read_table" "$lab/variant-lab/positions2/bin/read_table"
      "$lab/refined-bin/bin/read_table" "$lab/initial-bin/bin/literals" "$lab/refined-bin/bin/literals")
inputs=()
for bin in "${args[@]}"; do inputs+=(--input "$bin"); done
cd "$R"
python3 -B scripts/dev.py tool --task '#708' --jobs 1 --workspace "$work" \
 --input "$here/test.sh" --input "$here/compare.py" --input "$here/check.py" \
 --input "$here/../public-table-705-20261220/compare.py" \
 --input "$here/../main-capacity-689-20261220/family.py" "${inputs[@]}" -- \
 python3 -B "$here/check.py" "$work" "${args[@]}"
