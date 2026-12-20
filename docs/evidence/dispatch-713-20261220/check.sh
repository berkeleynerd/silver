#!/usr/bin/env bash
# Use a new output directory and a configured runner with matching proof inputs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$here/../../.." && pwd)
proof="$project/proof"
match="$here/../report-match-699-20261220/lean/ReportMatch.lean"
definition="$here/../declaration-702-20261220/lean/Defining.lean"
previous="$here/../public-table-705-20261220/lean"
mkdir "$1"
out=$(cd "$1" && pwd)
inputs=()
for file in "$here"/*.lean "$previous"/*.lean "$match" "$definition" "$proof/lean-toolchain" \
  "$proof/Silver/AxiomAudit.lean" "$proof/Silver/ScalarWorkerSingleEndpoint.lean" \
  "$CACHE"/Silver/{ScalarWorkerSingleEndpoint,ProcedureDeclarationHighSourceChecks,ComposeAtomAdmission,ProcedureNameTerminals}.olean \
  "$CACHE"/Silver/{ScalarInitializerSingleArgumentTokens,ScalarClosedRoutineNativeFrame}.olean \
  "$here/replay.py" "$here/check.sh" "$BIN"
do
  inputs+=(--input "$file")
done
cd "$R"
taskset -c 0-1 python3 -B scripts/dev.py tool --task '#713' --jobs 2 \
  --resource-reason "shared eight-CPU allocation with issues #712 and #716" \
  --workspace "$out" "${inputs[@]}" -- \
  python3 -B "$here/replay.py" "$BIN" "$out" "$proof" "$match" "$definition" "$CACHE" "$previous"
