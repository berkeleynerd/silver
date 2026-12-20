#!/usr/bin/env bash
# R is a configured Linux checkout. Give the build its own empty directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../.." && pwd)
mkdir "$1"
work=$(cd "$1" && pwd)
mkdir "$work/proof"
cp "$repo/proof/silver_proof_containers.gpr" "$work/proof/"
cp -r "$repo/src" "$work/production"
cp -r "$here/src" "$here/test" "$here/harness.gpr" "$work/"
cp "$here/../../report-match-699-20261220/native/src/"spelling.ad[bs] "$work/src/"
cp "$here/../../report-match-699-20261220/native/test/run_match.adb" "$work/test/"
cp "$repo/tests/report_projection_probe.adb" "$repo/tests/library_reports_probe.adb" "$work/test/"
cd "$R"
ulimit -s 65536
taskset -c 4-7 python3 -B scripts/dev.py tool --task '#702' --jobs 4 \
  --workspace "$work" --input "$work/src" --input "$work/test" --input "$work/production" \
  --input "$work/proof" --input "$work/harness.gpr" --input "$here/build.sh" -- \
  gprbuild -P "$work/harness.gpr" -p -j4 -XSILVER_HOST=linux-x86_64
