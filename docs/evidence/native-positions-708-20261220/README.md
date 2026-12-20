# Later source positions with fixed declaration storage

**[Research #708](https://github.com/berkeleynerd/silver/issues/708) · Linux x86-64 · 2026-12-20**

The private reader found `Update` at **[4098, 4104)** and its formal
`X` at **[4106, 4107)** in the 4,265-byte Main. It used the same
141 procedure slots and 585 formal slots as the unchanged reader.
Only whitespace moved the two defining names. Both private builds
returned the entire empty table on the one-byte overshoot. The fixture
guard ends just beyond the [last field crossing](../public-table-705-20261220/scale/README.md).
**Production still admits at most 4,096 bytes.**

## What failed and how the private repair works

[The first variant](variant/README.md) separates positions from fixed
storage. This exposed a dependency on physical length in a different
part of the scanner. For a suffix of 4,097 ordinary letters, the old
ghost [Literal_Length](../../../src/silver_output_lexical.ads#L323-L337)
returns one plus 4,096. Two quotes followed by 4,096 letters give the
same result through its other branch. Its declared maximum is 4,096.
GNATprove reported precisely those two range checks at lines 334 and
336. The apparent success of proofs using that helper depends on an
invalid contract implementation. The [executable](../../../src/silver_output_lexical.adb#L130-L171)
also raised `Constraint_Error` in four direct tests of its wider domain.

[The refinement](refine.py) changes the ghost count to Natural, still
bounded by remaining source bytes. The [sized matcher](../../../src/silver_output_lexical.ads#L345-L358)
and its [output caller](../../../src/silver_output_profile.adb#L680-L715)
require a complete literal **and** a decoded length within the existing
capacity for success. The executable returns failure before incrementing
a full counter for an ordinary character or a doubled quote. A closing
quote alone consumes no capacity. Prefix length remains exact until
failure. No input precondition was added. For the original text domain,
a complete literal has at least two delimiters, so the new length test
is redundant there.

[The 12 controls](literals.adb) include the last-byte close, invalid
characters, a bracket adjacency, an unterminated string, ordinary and
escaped final characters at capacity, and overruns through both branches.
The refined matcher handled all four overruns with `Matched = False`.
These calls test a scanner, independently of whether a source constitutes
a complete program.

## Focused proof

| Private inputs | Managed run | Flow | Proof | Unproved | Why3 leaves |
| --- | --- | ---: | ---: | ---: | ---: |
| First lexical and procedure-binding units | `20261220T141713-40e4d6587657` | 53 | 337 | 2 | 1,038 |
| Same units after refinement | `20261220T142040-377da16e6c58` | 53 | 340 | 0 | 1,049 |
| Refined Output_Profile.Literal_At | `20261220T142202-0bb9c2fe860e` | 5 | 23 | 0 | 69 |

These are experimental GNATprove 16.1 results over the full declared
domains of the selected routines. The first run deliberately remains
in the archive as a failed experiment. It exited with an error. Each
leaf in the two successful runs has a valid result, including when
another prover failed. The units had 14 recursive-contract or numeric
variant advisories, the caller run 131. Proof commands reserved four
workers on CPUs 4–7, with 4,000 MiB per solver, 60 seconds and 100,000
steps. The caller run selected only the subprogram at line 680.

These results leave other changed helper contracts, the complete
parser and composition with the input and package readers unproved.
The existing production Lean correspondence and the conditional
[#705 result](../public-table-705-20261220/lean/README.md) do not cover
the altered SPARK sources. No production proof changed or was rerun.

## Comparison and storage

[The comparison](compare.py) computes the expected table from the
original token slots before executing three builds. It includes all
616 prior cases, the remaining 169 lengths through 4,266, 48 independent
field placements, 120 comment edits with decoys and 24 additional late
failures. The four fields are both starts and both exclusive ends.
Each crosses 4,096, 4,097 and 4,098 in each of four renamings. Overlap
between groups gives 965 distinct byte strings in **977 cases**.

| Reader | Accepted | Empty on rejection |
| --- | ---: | ---: |
| Unmodified Silver sources | 323 | 654 |
| Private positions | 620 | 357 |
| Private positions and literal repair | 620 | 357 |

Managed test `20261220T142332-40aa811ca29b` compared all three against
expectations. The [adapter](../public-table-705-20261220/native/read_table.adb)
also queries an Ada String rebased to 11, reconstructs the entire
table, checks the callee lookup, formal slice, mode, bounds and type,
and queries the independent [#702 reader](../declaration-702-20261220/README.md).
[Both build variants](variant/prepare.py) add an empty-effects assertion.
The independent reader can still find names in well-formed inputs beyond
the fixture guard.

[Measurements](cost/README.md) on the first private variant show
352 more observed primary stack bytes for 4,265 versus 4,096 bytes,
with unchanged secondary stack usage. The two instrumented copy
sizes accounted for 91,964,600 requested bytes across all four
queries and other work in an accepted one-file test process. Fixed
table sizes avoid multiplying that cost by a larger source allowance.
They cannot accommodate an arbitrary number of declarations.

[Storage controls](storage/README.md) checked two distinct procedures.
Both fit the original tables. Reducing either pool to one slot hit that
pool's guard and returned empty metadata. A static singleton formal index
failed compilation at two guarded successors. The elaborated singleton
retained checks and enabled the negative control.

[Instrumented traces](trace/README.md) on nine comparison originals
distinguish two failures. A wrong procedure closing name stopped
installation. A bad Main footer failed after installation. Both forms
then returned empty tables. The successful 4,265-byte example installed
the procedure at cursor 4,207 and finished after trivia at 4,266.

## Next dependency

The report reader [still checks the whole source length](../../../src/silver_library_reports.adb#L1595-L1609)
even when the procedure's own name fits. [#710](https://github.com/berkeleynerd/silver/issues/710)
uses this private reader with real proof reports. The [capacity plan](../../unbounded-programs.md#eliminating-the-source-cap)
also requires independent accounting for dense declarations, nested
groups, the driver, model correspondence, and tool limits. This
experiment sets no replacement byte budget, changes no payload rule,
and leaves the [Oracle](../../../oracle.md) intact.

## Replay

From this revision run `python3 -B docs/evidence/native-positions-708-20261220/audit.py`
with assertions enabled. The [audit](audit.py) reconstructs both source
variants, checks input hashes, compares proof records and SARIF, checks
Why3 results and regenerates expected comparisons. It treats installed
tools and compiled executable hashes as external evidence. The
[collector](collect.py) rechecks all declared files on the original host.

For fresh Linux tests, export `R` as the configured checkout and use
an empty workspace. Check managed reservations first. Run the failed
diagnostic separately and inspect its two exact errors before continuing.

```bash
p=$PWD/docs/evidence/native-positions-708-20261220
lab=$(mktemp -d)
mkdir "$lab/variant-lab"
bash "$p/variant/build.sh" "$lab/variant-lab/positions2" "$PWD"
bash "$p/variant/build.sh" "$lab/variant-lab/control" "$PWD" --control
bash "$p/prove.sh" "$lab/proof1"  # expected diagnostic
```

```bash
bash "$p/refined.sh" "$lab/refined" units
bash "$p/refined.sh" "$lab/caller" caller
bash "$p/build.sh" "$lab/initial-bin" initial
bash "$p/build.sh" "$lab/refined-bin" refined
bash "$p/test.sh" "$lab"
```

## Review and cost

The [continuing instruction](../../session-memory.md#2026-12-20--follow-defining-positions-through-the-compiler)
covers isolated validation and publication. The lead integrated the
reader comparison, diagnosed the range failure, tested the refinement
and checked the evidence. The three subthreads were assigned GPT-6.3
Astra Max. Runtime settings, lead model and effort, token and billing
data were unavailable. Times below overlap on Linux x86-64.

| Work | Result | Approximate UTC or elapsed time |
| --- | --- | --- |
| Lead and private reader | Two failing range checks, four reproduced exceptions, checked refinement and comparisons | 14:11–14:37 |
| Variant, measurements and traces | Corrected build argument placement, kept observed idle stack variation, checked 96 processes and 27 traces | 14:12–14:35 |
| Storage controls | Reproduced static singleton failure, tested all three storage configurations | 14:19–14:32 |
| Independent review of `b7b46c1b8f` against `74e91ad0cc` | Rebuilt the archive, independently tokenized the cases and checked storage and cost. Clarified the earlier storage generator revisions. No blocker. | 3 min 40 s |
| Independent delta review through `dc77ef78d7` | Verified all trace events, positions, generator history and registered iterations. No blocker. | 45 s |

[All 21 managed runs](iterations.json) sum to 736.90 seconds, including
overlap and preparation. Four failed. The first build forwarded its job
count to GCC. The first proof exposed the two real range failures.
The idle stack sample varied by 16 bytes across processes. The static
one-slot formal control failed compilation. The corresponding repairs
and scope are recorded above. Preflight lease conflicts before
registration ran no native jobs. Where available, tool-phase times
are separate in the record.
