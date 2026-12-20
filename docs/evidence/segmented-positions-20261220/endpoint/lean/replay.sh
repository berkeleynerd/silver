#!/bin/sh
# Rebuild the #686 model with the project axiom audit in a fresh directory.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
proof=$(cd "$here/../../../../../proof" && pwd)
lean=$1
out=$2
mkdir -p "$out"
test -z "$(ls -A "$out")"
cd "$out"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=2
mkdir Silver
cp "$here/Endpoints.lean" "$proof/Silver/AxiomAudit.lean" Silver/
version=$("$lean" --version)
printf '%s\n' "$version"
pin=$(sed 's|^leanprover/lean4:v||' "$proof/lean-toolchain")
case "$version" in
  "Lean (version $pin,"*) ;;
  *) exit 1 ;;
esac
for path in "$lean" "$proof/lean-toolchain" "$here/replay.sh" Silver/*.lean
do
  sha256sum "$path" | sed 's|  .*/|  |'
done
for name in Endpoints AxiomAudit
do
  "$lean" -j2 -DwarningAsError=true -o "Silver/$name.olean" "Silver/$name.lean"
done
{
  printf '%s\n' 'import Silver.AxiomAudit' 'import Silver.Endpoints' '#silver_audit'
  sed -n 's/^theorem \([a-zA-Z0-9_]*\) .*/#print axioms Silver.Endpoints.\1/p' Silver/Endpoints.lean
} > Audit.lean
"$lean" -j2 -DwarningAsError=true Audit.lean
