#!/usr/bin/env bash
# Run from the configured tool host. STAGE is the retained #667 checkout.
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
tree=$(cd "$d/../../.." && pwd)
stage=$(cd "${STAGE:?set STAGE to the retained import checkout}" && pwd)
lab=$(cd "${1:?pass an empty output directory}" && pwd)
cpu=${CPUS:?select two allowed and available CPU IDs}
bind="$stage/.silver/linux-x86_64/lean-evidence.json"
inputs=(--input "$stage/.tools/linux-x86_64/lean/bin/lean" --input "$bind"
  --input "$tree/proof" --input "$tree/src" --input "$tree/scripts"
  --input "$tree/silver.gpr" --input "$tree/alire.toml"
  --input "$d"/production.json --input "$d/../native-positions-708-20261220"
  --input "$d/../public-table-705-20261220" --input "$d/../line-input-667-20261219"
  --input "$d/../main-capacity-689-20261220/family.py"
  --input "$d/../declaration-702-20261220/native/src"
  --input "$d/../report-match-699-20261220/native/src")
for f in "$d"/*.py "$d"/*.lean "$d"/run.sh; do inputs+=(--input "$f"); done
taskset -c "$cpu" python3 -B scripts/dev.py tool --task '#716' --jobs 2 \
  --resource-reason "host's eight-CPU allocation" --workspace "$lab" "${inputs[@]}" \
  -- python3 -B "$d/replay.py" "$stage" "$lab"
