#!/usr/bin/env bash
set -euo pipefail
taskset -pc 4-7 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
ev=$(dirname "$here")
work=$(realpath -m "$1")
python3 -B "$here/prepare.py" "$work" "$2" "$R"
cd "$R"
python3 -B scripts/dev.py tool --task '#712' --workspace "$work/.silver/linux-x86_64/compiler" --jobs 4 \
  --input "$work/src" --input "$work/proof" --input "$work/silver.gpr" \
  --input "$here/prepare.py" --input "$here/build.sh" --input "$work/.silver/linux-x86_64/generated" \
  --input "$ev/standalone-policy-710-20261220/materialize.py" \
  --input "$ev/native-positions-708-20261220/variant/prepare.py" \
  --input "$ev/native-positions-708-20261220/refine.py" \
  --input "$ev/../../scripts/bootstrap.py" --input "$ev/../../scripts/platforms.py" -- \
  gprbuild -p -P "$work/silver.gpr" -XSILVER_HOST=linux-x86_64 silver.adb
