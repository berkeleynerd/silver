#!/usr/bin/env bash
set -euo pipefail
taskset -pc 2,3 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${2:-$here/../../../..}" && pwd)
mkdir "$1"
work=$(cd "$1" && pwd)
evidence="$repo/docs/evidence"
packet="$evidence/native-positions-708-20261220"
cd "${R:?set R to the configured checkout}"
python3 -B scripts/dev.py tool --task '#708' --jobs 2 \
  --workspace "$work" --input "$here/run.sh" --input "$here/trace.py" \
  --input "$repo/src" --input "$repo/proof/silver_proof_containers.gpr" \
  --input "$packet/variant/prepare.py" --input "$packet/refine.py" \
  --input "$packet/compare.py" --input "$packet/records.json.xz" \
  --input "$evidence/main-capacity-689-20261220/family.py" \
  --input "$evidence/public-table-705-20261220/compare.py" \
  --input "$evidence/public-table-705-20261220/native" \
  --input "$evidence/declaration-702-20261220/native/src" \
  --input "$evidence/report-match-699-20261220/native/src" -- \
  python3 -B "$here/trace.py" "$work" "$repo"
