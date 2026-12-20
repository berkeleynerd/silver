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
test ! -s "$s.out"
test ! -s "$s.err"
```

Run `python3 -B applications.py CLOSE_LOG WIDE_LOG STATE_LOG PAIRED_ARCHIVE NEW_ARCHIVE`
from here with all three absolute compile logs and the workspaces still
available to collect and check the files. Use the matching
paired archive from the same runs. Timing fields differ on a new run.

## Linux runs and review

The lead used guest CPUs 6–7, a 64 MiB stack and two managed workers
with each proof or build command restricted to one job. The host mask
was 0–7. The measurements overlap other assignments using separate CPU
pairs. Durations include startup. The tool column excludes managed
preflight and teardown. For the failed first scan it gives the guarded
child's time. A successful wrapper can contain an intentional rejection
or guarded child stop.

| Lead run | Scope | Managed seconds | Tool seconds |
| --- | --- | ---: | ---: |
| `20261220T095832-7f2fa41de425` | Twelve small controls | 37.5 | 16.2 |
| `20261220T095936-e4ad61dc5128` | Large scan, wrapper failed on guard | 155.1 | 120.0 child |
| `20261220T100237-b2f952fa9c8f` | Ordinary project and plain reader | 155.8 | 123.2 |
| `20261220T100528-3c2687f3cc17` | Indexed discovery and failed flow option pilot | 34.4 | 12.1 |
| `20261220T100648-7012a3188a34` | Corrected flow and direct reader | 156.4 | 124.6 |
| `20261220T101003-753d0176f5b5` | Six column probes | 22.9 | 10.5 |
| `20261220T101136-bd89842734f0` | Close and Wide | 31.2 | 18.3 |
| `20261220T101657-985acbd8b3d1` | State | 34.5 | 22.7 |

The lead rechecked the managed input hashes for these eight runs and
the final five runs below against the original workspaces. The two
earlier State Lean development runs used different inputs and receive
no final credit. The linked experiment records retain unsuccessful
pilots and the final evidence. We used the [existing product baseline](../source-cap-623-20261220/README.md)
and did no new full compiler proof, full Lean replay or macOS run.
No language change or Rosetta coverage claim follows.

| Assignment | Work and result | Time observed |
| --- | --- | --- |
| Lead | Integration, the paired runs above, template and report comparisons, mutation controls and synthesis | Work started about 09:52 UTC |
| Position and endpoint proofs, CPUs 0–1 | Both isolated Lean audits passed with only the permitted foundations | Managed 55.3 and 17.0 s, tool 21.8 and 5.0 s |
| SPARK windows, CPUs 2–3 | Iterative release and corrected terminal handling. All checks passed. | Managed 44.0 and 14.2 s, tool 21.9 and 1.0 s |
| Source trace, CPUs 4–5 | Public pins and release comparison, including the separate project reader | About 09:54–10:07 UTC |
| Package comparison, CPUs 4–5 | Four focused tasks and growing ALI dependencies. Whole analysis detected the faulty leaf. | Managed 28.8 s, tool 16.9 s |
| Gemini Carbon High | Independent challenge to the proposed architecture from the supplied brief and Oracle | Initial print timeout at 180 s. Successful retry 312 s, 16,212 input and 34,274 output tokens reported by the CLI |
| Initial independent review, CPUs 2–3 | Checked both proof studies, native reports, 50 source pins and index, both large originals, controls and archive reconstruction | About eight minutes |
| Independent GPT-6.3 Astra Max, CPUs 2–3 | Checked component evidence, implications for current consumers, three application records and eight adverse controls | About 100 s and 71 s |

Carbon High was selected and reported by the client. Its successful
brief had SHA-256 `a1c6eb71dcbf76152e75b3a3d02384df44c48220c62e6a3a77e3fe1b3a645a7f`.
The reviewer suggested per-unit isolation. The component test supports
the smaller local argument but shows why coverage must include callees.
Per-unit isolation leaves the oversized original unresolved. We did
not adopt the suggestion that guarded interfaces guarantee solver
completion, or that direct code generation is the only possible
architecture. This was design advice before the final results.

The first technical review covered [78874a6d98](https://github.com/berkeleynerd/silver/commit/78874a6d9898725fc76758786f4ee02efbd72315)
and [3055695d69](https://github.com/berkeleynerd/silver/commit/3055695d6965e998a6e9331d2a20c8df76b89127),
the paired archive `672d40e21da65b29be2549c1c78f49b84e90b45f09b645adca125ba77dc82790`
and draft checker `28115f81e2fa`. The reviewer noted that comparing
sets alone did not tie each label to its instance. The revised checker
requires a separate match for each work order and session.

The [integrated evidence](https://github.com/berkeleynerd/silver/commit/b629c2b3491c5cfefd221a06bd8dad3415355aa2)
includes the reviewed component files unchanged and the new application
comparison. The second reviewer matched all three application records
to their raw workspaces and confirmed that no current proof consumer
relies on the colliding GIMPLE locations. The reviewer found one
transcription error and two shell issues. The indexed flow peak is
46,116 KiB. The replay now captures the nonzero scan status and tests
the output streams separately. No change to an experiment or result
was needed. Neither independent review repeated expensive proofs.

The Astra Max setting identifies the closing assignment. Earlier Codex
assignment settings were unavailable at handoff. Live Codex model,
effort, token usage and monetary costs were unavailable. No cost estimate
is inferred from the elapsed times.

The closing reviewer confirmed all three corrections and found no
blocker in the [synthesis](../../research/segmented-positions.md) at
SHA-256 `2e50b4a8836a710adc08f76c6488299382d50d52dd048610d712efdb54935fde`.
This last documentation check took about four seconds. The review
ledger was added separately.
