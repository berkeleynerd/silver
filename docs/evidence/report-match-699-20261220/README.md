# Matching Main.Update beyond 4,096 source bytes

**[Research #699](https://github.com/berkeleynerd/silver/issues/699) · Linux x86-64 · 2026-12-20**

A checked name span can replace the whole-source length test in this
one comparison. The [isolated SPARK matcher](native/src/spelling.adb)
found the name in all six source/report pairs, including one where
`Update` begins at **byte 65,369**. It checked the original and projected
report in every case. It never copied a shortened source or constructed a
qualified name at runtime.

**Use this approach for the next experiment.** The first remaining
dependency is deriving the defining declaration and its formal parameters
from the same original. A span pointing at `end Update` also spells
`Update`. The [current declaration reader](dependencies/README.md)
knows the difference but relies on the old position types and table
sizes. [#702](https://github.com/berkeleynerd/silver/issues/702) proposes
testing the reader next. Keep production admission at 4,096 bytes.
The [Oracle](../../../oracle.md) and [capacity plan](../../unbounded-programs.md#eliminating-the-source-cap)
still require a complete argument for all admitted compositions.

## What was proved

The caller owns one immutable original, a positive source identifier,
a declaration carrying that identifier and a span into the report. Each
span has a one-based start and byte count. For nonempty spans, first
check that the start lies in the string. Then test

```text
count − 1 ≤ length − first
```

This permits a final byte at the largest representable index. It never
forms an exclusive end past that index. A name still has at most 4,096
bytes, independently of source size. The quoted field has exactly seven
additional bytes. With standalone Main as the owner, the comparison
reads the opening quote, `Main.`, the name from the original, and the
closing quote. It folds ASCII A through Z. The comparison touches at most 4,103 distinct
field positions and 4,096 distinct source positions with constant local
state. With assertions enabled, loop invariants can reread earlier bytes.
This bound excludes parsing, caller storage and the test adapter's I/O.

* GNATprove checked the [contract and pointwise specification](native/src/spelling.ads)
  and [two loops](native/src/spelling.adb) for all one-based Ada Strings
  and typed arguments. It proved safe arithmetic and accesses, termination
  and exact Boolean agreement, including rejection of invalid spans.
  Native String lengths and positions remain bounded by `Integer'Last`.
  No maximum-sized String was allocated.
* [Lean](lean/README.md) proves the same pointwise rule equivalent to
  comparing a joined token and to a raw comparison with exact quotes.
  The proof covers arbitrary finite byte lists and allows different
  field positions if the selected bytes survive projection. We checked
  the mapping from the SPARK contract to the Lean definitions by inspection.
  The [fresh audit](lean/receipt.txt) covers 18 theorems, 107 declarations
  including the audit module, and only the three permitted foundations.
* The expected owner is a caller-supplied snapshot identifier, separate
  from the GNATprove entity key. The interface checks the tag. The caller
  must prevent reuse across originals and provide an authoritative name
  and an unescaped JSON field. The matcher neither recognizes declarations
  nor establishes that the report came from a particular invocation.

## Real reports and native comparisons

[exercise.py](exercise.py) checks both archived campaigns, regenerates
the exact original for each case, verifies source and raw report hashes,
and checks the five reports, Update model and two solver endpoints for
each run. It derives the name and formal offsets from this fixed grammar
using the full original. This fixture-specific extraction is outside
the SPARK proof. We used the unchanged [projection probe](../../../tests/report_projection_probe.adb)
and [report policy probe](../../../tests/library_reports_probe.adb)
alongside a separate [test adapter](native/test/run_match.adb).

| Earlier run | Source bytes | First byte of Update | First byte of X | Raw → projected report bytes | Existing policy probe |
| --- | ---: | ---: | ---: | ---: | --- |
| Silver base | 284 | 117 | 125 | 4,456 → 3,960 | Accepted |
| Silver below | 4,095 | 3,928 | 3,936 | 4,460 → 3,964 | Accepted |
| Silver edge | 4,096 | 3,929 | 3,937 | 4,460 → 3,964 | Accepted |
| Direct indexed | 4,097 | 3,930 | 3,938 | 4,460 → 3,964 | Outside admission |
| Direct default | 4,097 | 3,930 | 3,938 | 4,460 → 3,964 | Outside admission |
| Direct default | 65,536 | 65,369 | 65,377 | 4,468 → 3,972 | Outside admission |

The two direct 4,097-byte cases share identical Main bytes. These are
five distinct originals and six distinct reports. [#689](../main-capacity-689-20261220/README.md#controls)
and [#693](../project-discovery-693-20261220/README.md#what-ran) describe the
original proof, build and execution settings. They varied whitespace for
this one guarded addition. We reused their results. Larger programs with
additional game logic can require very different proofs.

In the six reports the quoted field begins at byte 800, before the
proof tree. We verified the extracted field's location by replacing the
selected token with JSON null and comparing the entire parsed result
against that one member change. The native projection agreed byte for
byte with an independent replacement of the check tree by `{}`.
A synthetic key reordering placed the field **after** the tree and
moved its start from 3,051 to 2,845 on projection. Both correct spans
matched. Reusing 3,051 exceeded the shorter report length. Another
test shifted a field one byte while staying in bounds and failed.

## What the negative cases show

The [record](results.json) contains 50 matcher calls, 16 projections
and 12 calls to the existing procedure policy. The 27 targeted span
and spelling tests include empty, shifted, oversized and maximum-integer
inputs, incorrect tags, both quotes, separators, case folding and an
identifier ending at EOF. Synthetic identifier lengths 1 and 4,096
matched and 4,097 failed. These are comparison inputs, without a claim
of valid Ada syntax or language membership.

The following deliberate changes used the 4,096-byte example. The policy
column is the existing standalone application report function called on
the projected bytes in the test probe. The last column describes the
extra check in our fixture audit using the original report.

| Change | Spelling matched | Existing policy accepted | Detected by |
| --- | --- | --- | --- |
| Wrong procedure spelling | No | No | Expected name |
| Missing Update coverage | Yes | No | Source entity inventory |
| Shifted declaration line | Yes | Yes | Exact declaration location |
| Shifted primary or check column | Yes | Yes | Two positions of the range check |
| Check attributed to Main | Yes | Yes | Expected owner of the addition |
| Missing proof row | Yes | Yes | One required range check in this example |
| Missing proof leaf | Yes | Yes | Two valid endpoints before projection |

The [policy](../../../src/silver_library_reports.ads#L70-L83) relies on a
trusted producer for faithful generation. It permits static elimination
and deliberately discards proof trees during projection. A single fixed
row count would be wrong for the full language. These injected changes
illustrate the scope of the policy. We observed no missing obligation
from GNATprove or stale build from Silver.

We also paired the real 4,095-byte report with the 4,096-byte original.
The spelling, expected check coordinates and policy still matched. The
sources have different bytes and digests despite sharing an ALI checksum,
model and object. In a separate mutation, changing the addition from
`X + 1` to `X + 2` left the spelling unchanged while breaking safety at
X = 8. Comparing to the original rejected the change. [Lean's same_name
theorem](lean/ReportMatch.lean) explains why the spelling check cannot
establish identity. Preserve fresh workspaces, stable source snapshots,
the full proof audit and the documented [producer premises](../../trusted-boundary.md#trusted-computing-base).

## Replay

From this research revision with Python 3.14 and assertions enabled,
the offline audit requires no solver. It checks the hashes of available
sources, compares SPARK results with SARIF and the summary, verifies
successful leaves, rejects a lost postcondition result, checks the Lean
receipt, and compares expectations with the saved native outcomes.
Its policy expectations are specific to the fixtures.

```sh
set -eu
D=$PWD/docs/evidence/report-match-699-20261220
printf '%s  %s\n' f74f04543cc1f60df6d90c21a3e1a43f6c13bc7db0c79203fda6cd035f68b754 "$D/records.json.xz" | sha256sum -c -
taskset -c 4-7 python3 -B "$D/audit.py"
```

With the original lab directory H, configured installations and managed
registry REG available, [collect.py](collect.py) checks the terminal
journals, all 422 declared input entries and the saved Lean log. It
rebuilds the archive with normalized local paths, including the proof
report, summary, SARIF, five Why3 sessions and the exercise results.

```sh
taskset -c 4-7 python3 -B "$D/collect.py" "$H" "$REG/runs" "$H/repacked.xz"
cmp "$D/records.json.xz" "$H/repacked.xz"
```

For a new native experiment set R to the absolute configured Linux
checkout. Use four available CPUs. These instructions and both scripts
use 4–7 on an eight-CPU host. [Lean replay](lean/README.md#replay)
uses a separate workspace. Commands below use Bash.

```bash
set -euo pipefail
D=$PWD/docs/evidence/report-match-699-20261220
export R
lab=$(mktemp -d)
mkdir "$lab/proof"
cp -r "$D/native/src" "$D/native/probe.gpr" "$lab/proof"
cd "$R"
ulimit -s 65536
taskset -c 4-7 python3 -B scripts/dev.py runs status --task '#699'
taskset -c 4-7 python3 -B scripts/dev.py tool --task '#699' --jobs 4 \
  --resource-reason "host's eight-CPU allocation" \
  --workspace "$lab/proof/obj" --input "$lab/proof/src" --input "$lab/proof/probe.gpr" -- \
  gnatprove -P "$lab/proof/probe.gpr" --subdirs=explore/match -U \
  --mode=all --report=all --warnings=error --checks-as-errors=on \
  --level=2 --timeout=60 --memlimit=4000 --no-loop-unrolling \
  --no-inlining --steps=100000
bash "$D/native/build.sh" "$lab/build"
bash "$D/native/test.sh" "$lab/build" "$lab/test" 2>&1 | tee "$lab/test.log"
sed -n '/^{/,$p' "$lab/test.log" | cmp "$D/results.json" -
```

Inspect the new proof reports for completion, coverage, warnings and
individual checks. Solver choices and timings can vary. The [build](native/build.sh)
copies unchanged product sources and both probes into private directories.
The proof project contains only the experimental package. The Ada adapter,
Python checks and probes are test infrastructure. The [test](native/test.sh)
uses the built binaries and exact retained fixtures. It leaves both
earlier experiments intact.

## Evidence and review

Baseline `5cffdebc36` matches the configured Linux checkout
`ac4519e3a9` in src, scripts, tests, proof, silver.gpr and alire.toml.
The twelve managed tool hashes match the [#689 installation](../main-capacity-689-20261220/README.md#linux-trials).
GNAT and GNATprove were 16.1.0 and native GPRbuild 26.0.0 (Alire 26.0.1).
We used 4,000 MiB per solver in the experimental matcher proof.
[Earlier application settings](../project-discovery-693-20261220/README.md#what-ran)
remain as recorded. No new production proof, whole-language audit,
application build or macOS trial was undertaken.

| Final run | Managed ID | Input entries | Managed seconds | Tool seconds |
| --- | --- | ---: | ---: | ---: |
| SPARK proof | 20261220T130421-2e3d78df75b9 | 16 | 17.497 | 6.196 |
| Build | 20261220T130515-333999ba72cd | 176 | 32.456 | 11.181 |
| Lean | 20261220T130650-c8fe5c5a98ff | 18 | 16.366 | 4.926 |
| Exercise | 20261220T131123-26455931a083 | 212 | 12.154 | 0.777 |

All six SPARK entities had full coverage. The 51 checks comprised 10
flow and 41 proof checks including 18 overflow checks, 12 index checks
and the Matches postcondition. There were no warnings, skipped proofs
or justifications on the final input. All 113 reported proof branches
had a valid result. The underlying sessions had 146 leaf goals excluding
five split parents. Of the leaves, 33 were discharged as trivial. Individual attempts included unknown and
signaled results. Only Alt-Ergo proved one branch of the postcondition.

The first SPARK trial `20261220T130332-b2ce85b63c2f` passed in 17.5 s
but the raw report contained four reassociation warnings. Parentheses
made evaluation order explicit. The [Lean record](lean/README.md#replay)
documents its 12.3 s failed pilot and correction. The initial native
exercise `20261220T130734-9c58429ae3e6` took 12.9 s. The moved field
and explicit negative expectations were added in
`20261220T130846-f262af72220d` (12.2 s). The final exercise added
indirect input paths and shared the test cases with the offline audit.
It produced identical JSON with the same three binaries.

Work began around 13:00 UTC. The three subthreads were assigned
GPT-6.3 Astra Max. Model and effort confirmation at runtime, lead settings,
tokens and cost were unavailable. Times overlap.

| Assignment | Result | Time observed |
| --- | --- | --- |
| Lead, CPUs 4–7 | SPARK proof, native comparisons, negative tests, journal checks and integration | Final native runs took 62.1 managed seconds |
| Lean, CPUs 0–2 | Checked spans, folded spelling, preserved field and raw comparison | Final run 16.4 managed seconds |
| Source trace, CPU 3 | Located position and metadata dependencies and the existing policy boundary | About five minutes |
| Independent review, CPUs 0–2 after Lean | Checked the raw workspaces, sessions, proof and model agreement, adverse cases and archive regeneration | About four minutes |

The reviewer checked [87b9968f2e](https://github.com/berkeleynerd/silver/commit/87b9968f2efe3b4916b8503f45398a9569dad83d)
through [58efe03a6a](https://github.com/berkeleynerd/silver/commit/58efe03a6a5605a627ca206ff9b6361ce1dcad30),
including 750 retained workspace entries. The reviewer identified the
indirect paired runner inputs and indexed project missing from the
earlier exercise journal. The final run includes all three. The reviewer
confirmed the identical outputs and found no remaining material blocker.
We also retained the five independently checked session files and
distinguished the out-of-range stale offset from an in-bounds shift.

The reviewer checked the [summary and session checks](https://github.com/berkeleynerd/silver/commit/00a8440b266b0487259fad1ad22a131b0f7de521)
in about ten seconds. We clarified the leaf count and distinguished
unique byte positions from repeated assertion reads. No blocker remained.
