# Segmented source, proof locations and automatic range checks

Linux x86-64 · 2026-12-20 · [#684](https://github.com/berkeleynerd/silver/issues/684)
and [#686](https://github.com/berkeleynerd/silver/issues/686) ·
[Decision and next step](../../research/segmented-positions.md)

Baseline [43f73d967e](https://github.com/berkeleynerd/silver/commit/43f73d967e2c53e97cae4612df70d7df38b177ac).
The compiler, runtime, project, scripts, catalogue, proofs and tests match
`ac4519e3a9`, the configured regression checkout used for the Silver
builds. Its executable matches the [#623 boundary run](../source-cap-623-20261220/boundary.json).
These experiments leave all production inputs unchanged.

| Question | Evidence | Boundary |
| --- | --- | --- |
| Can a position and EOF be identified without a fixed aggregate index? | [30 Lean theorems](lean/README.md) about encodings, traversal and comparing passes | Caller supplies stable identities and faithful data. |
| Can a verified component cross 2³¹? | [SPARK cursor and window](native/README.md), 37 flow and 115 proof checks, with an executed boundary test | Position seeded arithmetically. File I/O and correspondence to the Lean model remain open. |
| Can the installed tools use it? | [Paired controls](paired/README.md) with two actual 2 GiB originals and a [source trace](trace/README.md) | GPRbuild fails on the file length. Independent reader probes report inverted bounds. |
| Does selecting one unit remove the dependency? | [Three depths and one faulty leaf](components/README.md) | A focused root retained transitive specifications and missed the faulty leaf. |
| Can we produce a proof for the two endpoints from #623? | [Exact source and solver comparison](endpoint/README.md), [28 Lean theorems](endpoint/lean/README.md) | A terminating producer for this family. The correspondence of templates to the model is a manual argument. |

## Three Silver builds

All three fresh `silver compile` commands accepted the original inputs,
proved, built and linked them. Their copied application files matched
byte for byte. All three executables exited zero silently. This is a
smoke test. No final value of X is printed.

| Case | Application bytes | Sites in p.adb | Flow | Proof | Advisories |
| --- | ---: | --- | ---: | ---: | ---: |
| Close | 450 | 6:9 and 6:45 | 19 | 49 | 0 |
| Wide | 1,182 | 6:9 and 6:265 | 19 | 49 | 0 |
| State | 3,319 | 166:18 | 19 | 48 | 1 |

Each row covers six units including the selected runtime.
[The archive](applications.json.xz) retains the application originals,
project, compiler output, SPARK reports, summary, SARIF and Update's
Why3 session, with the absolute workspace replaced by `$CASE`.
[The comparison](applications.py) supplies original declarations, modes
and write sets to the [existing package audit](../../../tests/test_library_packages.py#L29-L34).
It additionally compares exact source bytes, command text, sites, leaf
counts, statuses and retries. For Close and Wide the SPARK files match
the [paired archive](paired/records.json.xz). The archive omits binaries.
The separate GCC dumps are from a different build of the same three
application files.

State uses the [original #623 fixture](endpoint/bind.py). This time the
actual Silver project completed, including the unused X advisory at
`main.adb:6:14`. The [production command](../../../src/silver.adb#L274-L283)
uses one job, 100,000 steps and a 1,000 MiB solver limit. The Why3 session
shows CVC5 exhausting its step budget on goal 0 (3,515,561 raw units),
then Z3 succeeding (27,332). CVC5 succeeded on goal 1 (2,620).
The report lists these groups in reverse order. The lower and upper
interpretation comes from [the retained experimental tasks](endpoint/README.md).
We matched the same original files, site and attempt pattern. The Silver
command does not save the dispatched SMT for byte comparison. The warning
is separate from both proof results. In this initialized example S9 is
9, so the final increment is never taken. The procedure proof must still
cover other entry values.

## Offline checks

From this directory inside the checkout, use Python 3.14 with assertions.
These commands use neither a network nor a solver. Each subdirectory
describes fresh runs, including actual settings, guards and tool limits.

```sh
set -eu
python3 -B trace/verify.py
python3 -B paired/check.py
python3 -B components/audit.py
python3 -B endpoint/bind.py
python3 -B applications.py
python3 -B challenges.py
```

[The adverse controls](challenges.py) exchange two generic work orders,
redirect one session, change one source space, remove a unit report,
lose the successful retry, duplicate a goal, drop a split result and
collapse the two same-line locations in both copies. All eight changes
were detected. These tests concern the combined research comparison.
They do not imply a general Silver checker for corrupted producer output.

To repeat State with an initialized Silver checkout, start at its root,
review headroom and select free CPUs. The two spacing cases are in the
[paired replay](paired/README.md#replay).

```sh
set -eu
d=$PWD/docs/evidence/segmented-positions-20261220
python3 -B scripts/dev.py runs status --task '#686'
silver=$(python3 -B scripts/dev.py paths --field executable)
s=$(mktemp -d)
python3 -B - "$d" "$s" <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, sys.argv[1])
from endpoint.bind import originals
for name, source in originals().items():
    (Path(sys.argv[2])/name).write_bytes(source)
PY
ulimit -S -s 65536
taskset -c 6,7 python3 -B scripts/dev.py tool --task '#686' --jobs 2 \
  --workspace "$s" --input "$s/main.adb" --input "$s/p.ads" --input "$s/p.adb" \
  --input "$silver" -- "$silver" compile "$s/main.adb" > "$s.log" 2>&1
exe=$(sed -n 's/^Executable: //p' "$s.log")
test -n "$exe"
taskset -c 6,7 timeout 5 "$exe" > "$s.out" 2> "$s.err"
test ! -s "$s.out" && test ! -s "$s.err"
```

Run `python3 -B applications.py CLOSE_LOG WIDE_LOG STATE_LOG PAIRED_ARCHIVE NEW_ARCHIVE`
from here with all three absolute compile logs and the workspaces still
available to collect and check the files. Use the matching
paired archive from the same runs. Timing fields differ on a new run.
