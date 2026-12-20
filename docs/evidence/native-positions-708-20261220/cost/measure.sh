#!/usr/bin/env bash
set -euo pipefail
taskset -pc 2 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
work=$(cd "$1" && pwd)
control=$(cd "$2" && pwd)
positions=$(cd "$3" && pwd)
probes=$(cd "$4" && pwd)
repo=$(cd "${5:-$here/../../../..}" && pwd)
family="$repo/docs/evidence/main-capacity-689-20261220/family.py"
cd "${R:?set R to the configured checkout}"
python3 -B scripts/dev.py tool --task '#708' --jobs 1 \
  --workspace "$work" --input "$control" --input "$positions" --input "$probes" \
  --input "$here/measure.sh" --input "$here/measure.py" --input "$family" -- \
  python3 -B "$here/measure.py" "$work" "$control" "$positions" "$probes" "$family"
