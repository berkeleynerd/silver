#!/usr/bin/env bash
set -euo pipefail
taskset -pc 0-1 "$$" >/dev/null
here=$(cd "$(dirname "$0")" && pwd)
proof=$(cd "$here/../../../proof" && pwd)
work=$(realpath -m "$1")
python3 -B "$here/copies.py" "$work" after proof
inputs=()
for f in "$here"/../public-table-705-20261220/retained/{audit.py,receipt.json} "$here"/{Count.lean,copies.py,lean.py,lean.sh} "$proof"/{lean-toolchain,generate_source_certificate.py} \
  "$proof"/Silver/{AxiomAudit,ScalarPrecedenceOpeningSource}.lean \
  "$CACHE"/Silver/{ScalarArrayAttributeNative,ScalarPrecedenceReaderGroups,SourceDeclarations,SourceLexer,CertificateWitness}.olean \
  "$work/src" "$BIN"; do inputs+=(--input "$f"); done
cd "$R"
exec python3 -B scripts/dev.py tool --task '#715' --jobs 2 --workspace "$work" \
  --resource-reason "host's eight-CPU allocation" "${inputs[@]}" -- \
  python3 -B "$here/lean.py" "$work" "$CACHE" "$BIN"
