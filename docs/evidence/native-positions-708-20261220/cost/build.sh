#!/usr/bin/env bash
set -euo pipefail
taskset -pc 2 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
work=$(cd "$1" && pwd)
control=$(cd "$2" && pwd)
positions=$(cd "$3" && pwd)
cd "${R:?set R to the configured checkout}"
python3 -B scripts/dev.py tool --task '#708' --jobs 1 \
  --workspace "$work" --input "$control" --input "$positions" \
  --input "$here/build.sh" --input "$here/probes.py" \
  --input "$here/rss.c" --input "$here/copies.c" -- \
  python3 -B "$here/probes.py" "$work" "$control" "$positions"
