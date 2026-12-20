#!/usr/bin/env bash
# Use a new lab directory. R is the configured managed-run checkout.
set -euo pipefail
taskset -pc 0,1 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${2:-$here/../../../..}" && pwd)
variant=${3:-"$here/../variant/prepare.py"}
variant=$(realpath "$variant")
family="$repo/docs/evidence/main-capacity-689-20261220/family.py"
mkdir "$1"
lab=$(cd "$1" && pwd)
cd "${R:?set R to the configured checkout}"
run=(python3 -B scripts/dev.py tool --task '#708' --jobs 2)
case ${4:-all} in
  all) modes=(normal procedures formals) ;;
  literal|formals) modes=("$4") ;;
  *) exit 2 ;;
esac
for mode in "${modes[@]}"; do
  build="$lab/$mode"
  testdir="$lab/$mode-tests"
  python3 -B "$here/setup.py" "$repo" "$variant" "$build" "$mode"
  "${run[@]}" --workspace "$build" --input "$build/src" --input "$build/test" \
    --input "$build/proof" --input "$build/harness.gpr" --input "$variant" \
    --input "$here/setup.py" --input "$here/replay.sh" -- \
    gprbuild -P "$build/harness.gpr" -p -j2 -XSILVER_HOST=linux-x86_64
  # The static singleton is a compile-only diagnostic.
  if [[ "$mode" == literal ]]; then continue; fi
  mkdir "$testdir"
  "${run[@]}" --workspace "$testdir" --input "$build/bin/storage_test" \
    --input "$here/check.py" --input "$here/replay.sh" --input "$family" -- \
    python3 -B "$here/check.py" "$build/bin/storage_test" "$family" "$testdir" "$mode"
done
