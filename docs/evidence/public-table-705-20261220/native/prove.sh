#!/usr/bin/env bash
# Copy production sources, appending a private static assertion to the body.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../.." && pwd)
mkdir "$1"
run=$(cd "$1" && pwd)
mkdir "$run/proof"
cp "$repo/proof/silver_proof_containers.gpr" "$run/proof/"
cp -r "$repo/src" "$here/probe.gpr" "$run/"
unit=silver_output_profile.adb
file="$run/src/$unit"
test "$(tail -1 "$file")" = 'end Silver_Output_Profile;'
line=$(wc -l < "$file")
sed -i '$d' "$file"
cat "$here/export.inc" >> "$file"
echo 'end Silver_Output_Profile;' >> "$file"
cd "$R"
ulimit -s 65536
taskset -c 4-7 python3 -B scripts/dev.py tool --task '#705' --jobs 4 \
  --resource-reason "host's eight-CPU allocation" --workspace "$run/obj" \
  --input "$run/src" --input "$run/proof" --input "$run/probe.gpr" \
  --input "$here/export.inc" --input "$here/prove.sh" --input "$repo/src/$unit" -- \
  gnatprove -P "$run/probe.gpr" -XSILVER_HOST=linux-x86_64 --subdirs=explore/export \
  --limit-subp="$unit:$((line+1))" --mode=all --report=all --warnings=error \
  --checks-as-errors=on --level=2 --timeout=60 --memlimit=4000 \
  --no-loop-unrolling --no-inlining --steps=100000 -u "$unit"
