#!/bin/sh
# Use only on a disposable child compiled from samples/periodic_worker.
set -eu
d=$(dirname "$0")
work=$(mktemp -d)
trap 'rm -f "$work/fixture.so"; rmdir "$work"' EXIT
gcc -std=c11 -fPIC -O2 -Wall -Wextra -Werror -shared -o "$work/fixture.so" "$d/clock_fixture.c"
timeout 45 python3 -B "$d/controlled.py" "$1" "$work/fixture.so"
