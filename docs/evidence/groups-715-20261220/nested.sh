#!/usr/bin/env bash
set -euo pipefail
taskset -pc 2-3 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
work=$(realpath "$1")
root=$(dirname "$work")
inputs=()
for v in before after control; do inputs+=(--input "$root/$v/bin/openings"); done
cd "$R"
python3 -B scripts/dev.py tool --task '#715' --jobs 2 --workspace "$work" \
 --input "$here/nested.sh" --input "$here/nested.py" --input "$here/observe.py" "${inputs[@]}" -- \
 python3 -B "$here/nested.py" "$root" "$work/results.json"
