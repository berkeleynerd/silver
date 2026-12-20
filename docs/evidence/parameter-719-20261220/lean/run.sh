#!/usr/bin/env bash
# Invoke from a configured Linux tool host with the retained #667 imports.
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
evidence=$(cd "$d/../.." && pwd)
tree=$(cd "$evidence/../.." && pwd)
stage=$(cd "${STAGE:?set STAGE to the retained import checkout}" && pwd)
lab=$(cd "${1:?pass an empty output directory}" && pwd)
cpu=${CPUS:?select two allowed and available CPU IDs}
inputs=(--input "$stage/.tools/linux-x86_64/lean/bin/lean"
  --input "$stage/.silver/linux-x86_64/lean-evidence.json"
  --input "$tree/proof" --input "$tree/src" --input "$tree/scripts"
  --input "$tree/silver.gpr" --input "$tree/alire.toml"
  --input "$d/../native.json.xz" --input "$evidence/names-716-20261220"
  --input "$evidence/native-positions-708-20261220"
  --input "$evidence/public-table-705-20261220" --input "$evidence/line-input-667-20261219"
  --input "$evidence/main-capacity-689-20261220/family.py"
  --input "$evidence/declaration-702-20261220/native/src"
  --input "$evidence/report-match-699-20261220/native/src")
for f in "$d"/*.py "$d"/*.lean "$d/run.sh"; do inputs+=(--input "$f"); done
taskset -c "$cpu" python3 -B scripts/dev.py tool --task '#719' --jobs 2 \
  --resource-reason "host's eight-CPU allocation" --workspace "$lab" "${inputs[@]}" \
  -- python3 -B "$d/replay.py" "$stage" "$lab"
