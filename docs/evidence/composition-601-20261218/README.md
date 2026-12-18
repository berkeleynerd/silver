# Smaller functions and separate packages on Linux

[Assessment and recommendation](../../research/compositional-verification.md) ·
[Issue #601](https://github.com/berkeleynerd/silver/issues/601) · 2026-12-18

All 23 measured GNATprove invocations passed. The most useful control
kept the same number of small functions and changed their packaging.
At 168 rules of each kind, four pairs in one package and four packages
took almost the same time. Separate packages reduced sampled peak
memory. At 40 rules the single large pair was faster than either split.
Each point is one observation in a fixed order. The small time differences
are insufficient to rank similar designs.

## What ran

[The generator](cases.py) produces original Ada/SPARK library units
with no user contracts. For each place from 1 to N it emits two rules.

- Chat increments Pending for distinct sender and reader in 1 .. 2 when
  Pending lies between zero and the place number plus three.
- Pickup adds the place number to Score for an eligible player when
  the item is unowned and the result stays between zero and 10,000.
  The initial score must be nonnegative. The private edit changes the
  first reward from one to two and tightens its guard accordingly.

For each kind, K functions partition 1 .. N into disjoint intervals
of equal width. Every valid place reaches exactly the same clause at
every K. Each leaf returns −1 on failure. Each dispatcher returns the
accepted value plus one if it lies in 0 .. 10,000 and zero otherwise,
including unknown places. The packed control moves all K pairs into
one package with distinct names. There is always a separate Dispatch
package. Equivalent here refers to this construction for each N and
edit, with the same input and result types. GNATprove checked safety.
It did not prove functional equivalence across test cases.

These examples use case statements and calls between application
packages outside the [Silver profile](../../../language.md#bounded-library-packages),
even at 3,954 bytes. They have no Main, live sessions, queue, effects,
runtime I/O or shared world. No binary was built or executed. The runs
exercise whole-project flow and proof with different function and package
boundaries. They do not simulate a future independent compiler for each
component.

## Measurements

[Machine-readable results](measurements.json) include exact byte counts,
phase input and report fingerprints, largest leaf and dispatcher work
orders, aggregate sizes, samples and visible translation commands.
A row identifies N, K and phase. The suffix **p** puts K pairs in one
package. Base and fresh use empty object directories. Fresh repeats the
edited inputs in isolation. Unchanged and edit use the existing project.

Tree and Why are sampled peak MiB for the entire GNATprove process tree
and one `gnatwhy3` process respectively. A zero means none was sampled.
Order and SMT are the largest saved `.gnat-json` and `.smt2` files in
bytes. Report is total `.spark` bytes. These size proxies include
serialization overhead. Proof and flow count original reported sites.

| Case | Source bytes | Seconds | Tree | Why | Order | SMT | Report | Proof | Flow |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6-1-base | 3954 | 2.502 | 155.0 | 69.2 | 87338 | 6543 | 27871 | 14 | 6 |
| 16-1-base | 7737 | 3.349 | 165.4 | 79.8 | 199031 | 14796 | 49681 | 34 | 6 |
| 16-2-base | 8592 | 4.104 | 156.8 | 72.3 | 109687 | 8321 | 55925 | 34 | 8 |
| 21-1-base | 9632 | 3.877 | 174.7 | 89.5 | 254895 | 18856 | 60587 | 44 | 6 |
| 40-1-base | 16833 | 5.698 | 192.1 | 104.5 | 469554 | 34284 | 102045 | 82 | 6 |
| 40-1-unchanged | 16833 | 0.553 | 46.3 | 0.0 | 469554 | 34284 | 102045 | 82 | 6 |
| 40-1-edit | 16833 | 2.333 | 172.3 | 93.4 | 469554 | 34284 | 95392 | 82 | 6 |
| 40-1-fresh | 16833 | 5.754 | 191.6 | 104.4 | 469554 | 34284 | 102045 | 82 | 6 |
| 40-4-base | 19410 | 7.884 | 158.3 | 73.3 | 132026 | 9933 | 120775 | 82 | 12 |
| 40-8-base | 22842 | 10.715 | 154.8 | 68.4 | 131380 | 19687 | 145872 | 82 | 20 |
| 40-8-unchanged | 22842 | 0.582 | 46.2 | 0.0 | 131380 | 19687 | 145872 | 82 | 20 |
| 40-8-edit | 22842 | 2.115 | 146.2 | 65.5 | 131380 | 19687 | 141879 | 82 | 20 |
| 40-8-fresh | 22842 | 13.495 | 153.5 | 68.6 | 131380 | 19687 | 145872 | 82 | 20 |
| 40-8p-base | 22069 | 10.397 | 178.3 | 68.6 | 131934 | 19851 | 139713 | 82 | 20 |
| 42-2-base | 18450 | 6.381 | 175.6 | 91.0 | 254910 | 18865 | 112645 | 86 | 8 |
| 80-1-base | 31993 | 11.285 | 229.3 | 139.2 | 928394 | 66764 | 189531 | 162 | 6 |
| 80-8-base | 38006 | 13.157 | 158.7 | 73.4 | 132026 | 19689 | 233040 | 162 | 20 |
| 84-4-base | 36086 | 11.355 | 174.8 | 90.9 | 254910 | 18865 | 216767 | 170 | 12 |
| 168-1-base | 65626 | 33.313 | 332.5 | 236.8 | 1938498 | 138506 | 383261 | 338 | 6 |
| 168-4-base | 68207 | 19.805 | 191.5 | 104.4 | 492595 | 35960 | 400055 | 338 | 12 |
| 168-4p-base | 67894 | 19.715 | 206.8 | 104.4 | 505843 | 36012 | 397978 | 338 | 12 |
| 168-8-base | 71651 | 22.505 | 175.1 | 90.6 | 254952 | 19696 | 425024 | 338 | 20 |
| 168-8p-base | 70878 | 21.333 | 204.8 | 90.7 | 263979 | 19860 | 419663 | 338 | 20 |

**Fixed work per function.** With 21 places per pair and 1, 2, 4 and
8 packages, total source grew from 9,632 to 71,651 bytes. The largest
order stayed around 255 kB and sampled `gnatwhy3` near 90 MiB. The
dispatcher order grew from 43,994 to 131,389 bytes. At N = 40 the
largest SMT file fell from 34,284 to 9,933 bytes between one and four
pairs, then rose to 19,687 at eight. The dispatcher now produced the
largest file. A caller depending on every component still grows.

**Fixed total rules.** At N = 168, moving from one pair to eight
packages cut the largest order from 1,938,498 to 254,952 bytes but
raised their sum from 3,609,662 to 4,010,786. Source grew by 6,025
bytes. Both have 338 overflow checks. The extra declarations require
14 more termination checks. Neither total bytes nor the number of
reported checks describes the hardest solver task.

**Rechecking.** Both unchanged runs reused outputs with no observed
body translation. After the private edit the verbose proof commands
showed Dispatch and Rules_001 translating in both layouts. Only the
Rules_001.Pickup work order changed. All edited work orders matched
their respective fresh runs byte for byte. This does not identify
which earlier solver attempts were reused. Warm times include the
driver's dependency checks. The incremental benefit of packaging alone
remains unclear.

## Coverage and stale evidence

[The audit](audit.py) reconstructs source filenames, entity and call
identities, sites and input hashes for these templates. It checks the
saved report manifest, every package's full SPARK coverage, direct calls
in proof ALIs, absence-of-run-time-errors claims and their Effects and
callee dependencies. It compares native and SARIF diagnostics by owner,
rule, line and column. All sites passed with no warnings, skipped proof
or assumptions introduced by pragma. Each of the 2N + 2 additions has a
matching Why check label and two reported CVC5 splits marked Valid.
Flow accounts for 2K + 2 termination checks and two initializations.
These equations apply to these exact programs and producer. The audit
does not parse every Why formula or establish universal tool fidelity.

Both edited directories contained **166** saved SMT files. Each clean
edit had **164**. The two old split files remained at suffix `_1`.
The changed queries under `_2` matched fresh `_1` bytes. Counting files
would overstate current work. This is a property of saved debug files,
with no observed incorrect solver answer.

Six controls use temporary copies of the eight-package edit. A stale
input digest, a missing site, a duplicate replacing a different site,
a missing split and a missing dependency each failed audit, even after
refreshing the report digests and size totals. Substituting the original
Pickup work order passed local site checks because the changed numbers
occupy the same positions. Its digest differed from the fresh translation.
[Selected originals](edit-examples.tar.xz) retain Dispatch and Rules_001
reports, ALIs and orders, overall summaries and example solver files.
The other raw workspaces and journals are local. [Run identities](runs.json)
include the archive hash, ordered cases, prepared inputs, tool hashes
and original log and journal digests.

Separately, [four Silver membership checks](admission.json) with
[complete original sources](admission.py) gave exits 0, 0, 2, 0.
Changing a transitive write invalidated a guard. Repeating the guard
restored acceptance. These are compiler `check` outcomes only.

## Method and replay

The [managed runs](runs.json) used the Linux x86-64 installation at
`d34b71aa4a`. Production files match research base `c2c906a228`.
The matrix took 161.017 seconds and the controls 93.565 including
managed setup. Both were serial with one worker on guest CPU 4 of eight.
All 16 prepared inputs and 12 recorded tool binaries matched on
recheck. The runner registered the generators and tooling. The
[measurement script](measure.py) generated sources inside the leased
workspace and checked their bytes and GPR before and after each run.
A five-case pilot (`20261218T213726-fa81838e52a0`) lacked the final
dispatcher arithmetic and saved queries. It is excluded.

GNATprove FSF 16.1.0 used the [application settings](../../../src/silver.adb#L263-L277)
for package programs, including one job, 100,000 steps and 1,000 MiB
per prover, plus verbose output, separate subdirectories and saved VCs.
The compiler's own proof policy is separate. Times in the table span
the prover invocation, polling and final input check, excluding managed
preflight and report copying. Filesystem caches were warm. Sampling
walked Linux `/proc` with a 25 ms sleep between polls. Shared pages
can be double counted, and short peaks missed.

Each phase required at least 24 GiB available and 4 GiB disk free on
both scratch and /tmp. Stop above 12 GiB tree RSS, below 12 GiB
available or 3 GiB disk free, or after 240 seconds. These are sampled
guards. The lowest sampled available memory was 61,929 MiB. No guard
fired. This says nothing about a 96 GB allocation.

For a Linux replay from a provisioned checkout use Python without
optimization. Inspect the managed summary first, choose one available
guest CPU and a new output parent. Keep the series sequential in the
recorded order. The following assumes CPU 4 is available.

```sh
set -eu
ulimit -s 65536
python3 -B scripts/dev.py runs status --task '#601'
python3 -B scripts/dev.py paths
d="$PWD/docs/evidence/composition-601-20261218"
out=$(mktemp -d)
cpu=4
art="$PWD/.silver/linux-x86_64"
prover="$art/image-tools/bin/gnatprove"
for series in matrix controls
do
    mkdir "$out/$series"
    labels=$(python3 -B -c 'import json,sys
print(*json.load(open(sys.argv[1]))["runs"][sys.argv[2]]["labels"])' "$d/runs.json" "$series")
    taskset -c "$cpu" python3 -B scripts/dev.py tool --task '#601' \
        --workspace "$out/$series" --jobs 1 \
        --resource-reason "host's eight-CPU allocation, serialized one-worker application comparisons" \
        --input "$d/cases.py" --input "$d/measure.py" --input "$prover" -- \
        python3 -B "$d/measure.py" "$out/$series" "$prover" $labels
done
taskset -c "$cpu" python3 -B "$d/audit.py" "$out/matrix" "$out/controls" > "$out/results.json"
taskset -c "$cpu" python3 -B "$d/admission.py" "$art/compiler/bin/silver" "$out/membership" > "$out/admission.json"
cmp "$d/admission.json" "$out/admission.json"
```

The last byte comparison assumes the same compiler binary. Otherwise
compare the input digests, diagnostics and statuses separately. Expect
paths, timing, resource readings and raw report hashes to vary.

## Next measurements

If selected, generate N = 320 then 640 with K = 1, 4, 8 and 16, also
packing each split. For N = 640 the separate-package sources would
occupy 246,402, 248,991, 252,439 and 259,339 bytes respectively.
These are generator sizes only. No 128 or 256 KiB proof was attempted.
Also keep 20 places per pair and vary K through 1, 2, 4, 8, 16 and 32.
The final layout would reach 273,139 bytes. Stop before it if 256 KiB
is the chosen ceiling. Compare equal rule counts and record source
overhead. Never infer a safe bound by extrapolating this series.

Repeat with randomized order and separate fresh directories. Report
medians and ranges, unchanged and edited incremental costs, fresh
controls, process peaks, actual imported definitions, solver work,
report sizes and full site coverage. Include interface, effect and
stale-dependency changes. Add separate dense String and nested
expression stresses at small sizes first. In [October](../unbounded-programs/scoping-research.json)
a dense 4 KiB input took 1,376.7 seconds and 6.03 GiB tree RSS. The
8 KiB test hit its 14 GiB guard. Those earlier eight-job measurements
are a warning about workload shape, with a different command and host
load. Retain stops as stops. Preserve current managed allocations and
the eight-CPU ceiling. Recheck actual headroom before each phase,
retain the guards above and stop scaling on a resource stop, failed
check or unexplained coverage difference.

## Independent review and scope

An independent reviewer checked [`4dc27459cf`](https://github.com/berkeleynerd/silver/commit/4dc27459cfabbab37e3a4cdc294b659a11b6bd4c)
against `c2c906a228` on Linux, including all 23 measurements, both
journals, prepared inputs, compiler and tool identities, archived files,
the stale and fresh work orders and size projections. The reviewer
found no material issue with the evidence, recommendation or scope.
The timing comparison remains limited to single observations.

The lead checked all 37 archive members against their originals and
reconciled 3,170 rule occurrences across the 23 source snapshots,
including repeated phases. For each interval the dispatcher calls the
expected kind of function with the original arguments and its leaves
cover the exact places, guards and arithmetic. This is a static fixture
check. The follow-up records the review and clarifies the research
sequence on the roadmap. Changes are disjoint from all 3,436 tracked
inputs in the [#421 validation](../integrated-mailbox-602-20261218/delivery/input-comparison.json).
No complete compiler proof, Lean audit or regression suite was rerun.

| Work | Model and selected effort | Elapsed seconds | Output tokens | Estimated USD | Result |
| --- | --- | ---: | ---: | ---: | --- |
| Composition | GPT-6.3 Astra Max | 209 | 7,262 | 2.64 | Distinguished locality from a replacement theorem |
| Native context | GPT-6.3 Astra Max | 222 | 7,682 | 2.25 | Identified imported equations, transitive flow and replay limits |
| Capacity | GPT-6.3 Astra Extra High | 166 | 6,036 | 1.41 | Located existing arithmetic and tool constraints |
| Lead through 21:50:10 UTC | GPT-6.3 Astra, effort unavailable | 962 | 37,986 | 7.81 | Ran comparisons, checked coverage and wrote the assessment |
| Independent review | GPT-6.3 Astra Extra High | About 100 | 298 partial | 0.06 partial | Verified the conclusions and original data |

AgentsView supplied model names, output counts and pricing estimates
including inputs and cache usage. The lead row is partial. The reviewer
reported elapsed time and the available usage covers only the first
nine seconds through 21:50:19 UTC. Effective efforts, backend revisions
and actual charges were unavailable. Agent times overlap and include
waiting. Managed execution times are listed separately above.
