#!/usr/bin/env bash
# Use the unmodified production reader in a fresh directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../.." && pwd)
mkdir "$1"
work=$(cd "$1" && pwd)
mkdir "$work/proof" "$work/test"
cp "$repo/proof/silver_proof_containers.gpr" "$work/proof/"
cp -r "$repo/src" "$here/harness.gpr" "$work/"
cp "$here/../../declaration-702-20261220/native/src/"defining.ad[bs] \
   "$here/../../report-match-699-20261220/native/src/"spelling.ad[bs] \
   "$here/read_table.adb" "$work/test/"
cd "$R"
ulimit -s 65536
taskset -c 4-7 python3 -B scripts/dev.py tool --task '#705' --jobs 4 \
  --workspace "$work" --input "$work/src" --input "$work/test" --input "$work/proof" \
  --input "$work/harness.gpr" --input "$here/build.sh" -- \
  gprbuild -P "$work/harness.gpr" -p -j4 -XSILVER_HOST=linux-x86_64
