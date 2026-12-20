#!/usr/bin/env bash
set -euo pipefail
taskset -pc 4-7 "$$" >/dev/null
ulimit -s 65536
here=$(cd "$(dirname "$0")" && pwd)
ev=$(dirname "$here")
trial=$(realpath "$1")
root="$trial/.silver/linux-x86_64"
mkdir "$2"
work=$(realpath "$2")
cd "$R"
python3 -B scripts/dev.py tool --task '#712' --workspace "$root" --workspace "$work" --jobs 4 \
  --input "$trial/src" --input "$root/generated" --input "$root/compiler/bin/silver" \
  --input "$here/test.sh" --input "$here/exercise_driver.py" --input "$here/inject.py" \
  --input "$ev/main-capacity-689-20261220/family.py" --input "$ev/main-capacity-689-20261220/measure.py" \
  --input "$ev/segmented-positions-20261220/paired/runner.py" --input "$ev/segmented-positions-20261220/paired/inputs.py" \
  --input "$TRACE" --input "$TRACE_LIB" --input "$R/.silver/linux-x86_64/image-tools/bin/gnatprove" \
  --input "$R/.silver/linux-x86_64/compiler/bin/silver_image_adapter" -- \
  env "LD_LIBRARY_PATH=$TRACE_LIB" python3 -B "$here/exercise_driver.py" "$work" "$trial" "$TRACE"
