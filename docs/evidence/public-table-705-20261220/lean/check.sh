#!/usr/bin/env bash
# Run in a configured checkout with a matching complete cache.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$here/../../../.." && pwd)
proof="$project/proof"
match="$here/../../report-match-699-20261220/lean/ReportMatch.lean"
definition="$here/../../declaration-702-20261220/lean/Defining.lean"
mkdir "$1"
out=$(cd "$1" && pwd)
inputs=()
for file in "$here"/*.lean "$match" "$definition" "$proof/lean-toolchain" \
  "$proof/Silver/AxiomAudit.lean" "$proof/Silver/ScalarWorkerSingleEndpoint.lean" \
  "$CACHE"/Silver/{ScalarWorkerSingleEndpoint,ProcedureDeclarationHighSourceChecks,ComposeAtomAdmission,ProcedureNameTerminals}.olean \
  "$here/replay.py" "$here/check.sh" "$BIN"
do
  inputs+=(--input "$file")
done
cd "$R"
taskset -c 4-7 python3 -B scripts/dev.py tool --task '#705' --jobs 4 \
  --resource-reason "host's eight-CPU allocation" --workspace "$out" "${inputs[@]}" -- \
  python3 -B "$here/replay.py" "$BIN" "$out" "$proof" "$match" "$definition" "$CACHE"
