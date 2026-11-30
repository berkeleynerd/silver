# Scalar expression capability: planning and focused implementation evidence

This packet supports #444 / milestone 29 and the first increment #461. It
contains bounded source/design analyses, experimental producer evidence and
canonical focused implementation checks.
It is not a complete native or Lean assurance checkpoint and does not establish
support for the planned language. The authorization is on main through PR #460;
the capability plan is in `docs/scalar-expression-calls.md`.

## Inputs and observations

The design analyses inspected compiler/proof sources at `21d96dbc3c`, which
match the governed sources on authorization main `91bc7c0074`; later intervening
commits changed records. The native and Lean designers selected Astra Max; the
scope/Rosetta analyst selected GPT-6.1 Sol Extra High. Runtime-confirmed settings,
token/cost measurements and individual analysis durations were not exposed.
Their reports are retained in `design/` and are planning judgments, not proof
results. The lead checked the actual producer records below.

The producer project files use the application switches in `src/silver.adb`:
GNAT 2022 mode, assertions and overflow checks; GNATprove all flow/proof and
reporting, level 2, cvc5/z3/altergo, 100000 steps, no timeout, 1000 MiB per solver,
no loop unrolling and no inlining. One worker deliberately matches the current
application proof recipe. Managed build runs reserve the available eight CPUs
and use `-gnatdM`; all workers inherit allowed guest CPUs 0–7. These are exploratory
projects, not canonical complete-helper checks or Silver-admitted applications.
The source files deliberately exercise proposed syntax before admission changes.

| Run | Outcome and actual scope | Managed elapsed |
| --- | --- | --- |
| `20261130T143038-51c75f636c21` | Success: eight Main-local functions, 8 termination flow checks + 5 division proof checks = 13. Four native `operator-reassociation` warnings and four matching SARIF open/warning/external records, for same-level `+`/`-`, `*`/`/`, `/`/`mod`, `rem`/`*`. No such record in the grouped, mixed-precedence, signed-mod or abs functions. | 7.08 s |
| `20261130T143214-aca15b11d907` | Failed build invocation: the managed tool appended `-j8` after `-cargs:Ada`, causing GCC to reject it. This is a command-construction failure, not a source rejection. | 4.25 s |
| `20261130T143238-c74ce3a14486` | Corrected build succeeds using `-gargs` after `-gnatdM`, returning subsequent worker flags to gprbuild. The frontend emits an ordinary warning recommending parentheses around unary-minus/mod. Compilation, binding and linking succeed; no execution/output claim. | 4.86 s |
| `20261130T143349-d84fe7f8d293` | Failed package probe: experimental Main placed a configuration SPARK_Mode pragma after its context clause. The original failed source is retained separately. | 4.61 s |
| `20261130T143431-526a05aa11cd` | Corrected package probe succeeds: 1 function termination check; one exact advisory in `ops~1.spark` at `ops.adb:4:19`; none in Main or from the folded specification constant. | 5.02 s |
| `20261130T143904-527a533b7cd9` | Seven new/affected Python auditor tests pass, including exact native/SARIF advisory metadata, source ownership, unchanged safety/termination counts, package policy and existing package rejection cases. This run covers the uncommitted Python/test bytes captured in its input inventory, before native parser completion. | 7.10 s |

The two failed attempts retain their failed outcomes. The managed elapsed figures
include preflight; they are not solver-only or complete feature timings. The
successful arithmetic and package proof reports are discovery evidence under
the experimental runner mode. The narrow report-policy extension and universal
source/semantic proofs still require canonical validation and independent review.

## Retention and reproducibility

`producer/input/` contains the first arithmetic source and project;
`producer/package-input/` contains the corrected three-unit source and project.
`producer/failed-main-pragma-placement.adb` preserves the rejected Main bytes.
Original project paths and commands are in each run's captured events. The
project output directories are relative to their original scratch inputs; this
packet is evidence, not an instruction to run in place.

`runs/<id>/` retains deterministic gzip copies of the managed event/input records,
logs and original native/SARIF/summary reports where present. Event records
capture the actual tools, resource settings, source inputs and outcome; successful
managed tool outcomes may have a null `returncode` in the finished event, while
the success event and retained output supply their actual completion status.
`artifact-manifest.json` identifies every compressed artifact's original path,
size and uncompressed SHA-256. Verify by decompressing and hashing those bytes;
no cache or binary attestation beyond the existing runner provenance is claimed.

## First implementation checks — 2026-11-30

Native parser candidate `94a5724dd6` builds in managed run
`20261130T144424-30445580a65b` with six workers on guest CPUs 0–5. The source
includes the typed interval `Absolute`, Ada precedence/sign levels, checked
left-fold tails and keyword charging in both work-budget scans. The separate
[independent association review](../../reviews/review-scalar-operators-association-20261130.md)
approves the pinned premise with explicit validation limits.

Test attempt `20261130T144603-b211fd858f50` executed no tests: the lead incorrectly
passed a full Python command to `dev.py test`, which appends unittest discovery
arguments. The corrected `-k` selection ran 17 test identities in
`20261130T144720-57725eaeef19`. It passed native advisory controls and ordinary
operator boundaries; five failure subcases came from two test fixtures: four
still demanded the intentionally superseded Main advisory rejection, and one
incorrectly assumed a body array-cell read retained its exact elaboration value.
Commit `faeaada8ae` corrects those fixtures and adds a source-limit grouping test.

Run `20261130T144824-da2a0cd7c0f3` passes both corrected test identities but the
new near-4096-byte parenthesized initializer raises `STORAGE_ERROR` at the
inherited 8192 KiB stack. This is a real candidate parser failure, unlike the
fixture/invocation errors. It blocks the expensive integrated checkpoint and is
being repaired without reducing admitted source capacity. These failed runs
remain failed. The initial failed build's `reports/` files are snapshots of
already-present reports, not outputs produced by that failed compilation.

## Grouping repair and focused contracts — 2026-11-30

The implementation snapshot for the native checks below is `9cfb5a9553`.
It includes the stack-depth repair `4164fc9cb6` and two fresh current-cursor
Static ghost calls; the latter change is proof-only. The source budget work
`bddad70b85` was imported as `a7ca69210c`, the base of this evidence update.
Exact run inputs and tool settings remain in the original events, rather than
being inferred from the later documentation commit.
The recorded digests of `silver_scalar_expressions.ads`, its body,
`silver_scalars.ads` and `silver_output_profile.adb` match those Git bytes in
each of the five native successes below.

The [depth record](native-depth-evidence.md) distinguishes the prior executable,
first candidate and repaired executable. The candidate failed at 2,004 nested
parentheses in a 4,096-byte source with an 8 MiB soft stack. The repaired binary
accepted that input and all ten other prescribed repair cases in
`20261130T145816-10e7850904f0`; its sources and probe scripts are retained in
`depth-input/`. The combined 27-test run `20261130T145911-aefaa2826d84` passes
(48.07 s managed elapsed). These observations do not establish universal
parser assurance.

The canonical native checks use the final solver policy, complete helper
contracts and the full declared domains. Each successful report records empty
`skip_flow_proof`, `skip_proof` and `pragma_assume` lists. The
[native focused record](native-focused-461.md) explains coverage and the proof
repair; dependency contracts in GNATprove's ordinary `assumptions` metadata
remain distinct from `pragma_assume`.

| Run | Complete focused scope | Owned entities | Flow / proof | Managed elapsed |
| --- | --- | ---: | ---: | ---: |
| `20261130T151016-ebb3beb768e7` | Whole `Silver_Scalar_Expressions` | 33 | 63 / 433 | 115.79 s |
| `20261130T151300-1573ebe766d9` | Whole `Silver_Scalars`, including `Absolute` | 29 | 28 / 17 | 10.00 s |
| `20261130T151412-fc972e6349ec` | `Silver_Output_Profile.Work_Tail` | 1 | 2 / 43 | 32.75 s |
| `20261130T151540-2c1e8cf3bfe3` | `Silver_Output_Profile.Within_Work_Budget` | 1 | 2 / 90 | 73.79 s |
| `20261130T151657-4878a643b640` | `Silver_Output_Profile.Charge_Unit` | 1 | 8 / 29 | 32.23 s |

The first whole-parser attempt `20261130T150211-2f78791897a8` remains failed
(383.28 s): precisely two unproved assertions, `VC_ASSERT` at
`silver_scalar_expressions.adb:574:38` and `:678:38`. The successful rerun
follows the changed ghost-call source; it does not relabel the failed run.
The two whole-unit successes used six automatic workers on CPUs 0–5. The three
budget helpers used five automatic workers on CPUs 0–4, preserving capacity
for concurrent Lean and the separately managed design review.

## Focused Lean foundations and retained failures

These are focused incremental builds and axiom audits, with the existing
allowed foundations `[propext, Classical.choice, Quot.sound]`. They are not a
clean complete kernel/provenance checkpoint. Native execution and Lean build
durations are separate from whole-team elapsed time.

| Run | Successful scope and implementation | Audited declarations | Managed elapsed |
| --- | --- | ---: | ---: |
| `20261130T144320-1360e294a816` | Typed interval/obligation foundation at `8eac79c72c`: `IntegerChecks`, `ScalarExpressionConstants`, `ScalarProcedureNoninterference` | 7,735 | 59.46 s |
| `20261130T145354-c013895b1629` | Numeric source bridge `f810a35222`: `ScalarsNativeSourceBridge` | 3,289 | 135.96 s |
| `20261130T145750-8e9402f0b09f` | `ApplicationAdmissionChargeEquations` | 16,681 | 92.12 s |
| `20261130T151257-66d7a3ab0489` | Budget work `bddad70b85`: `ApplicationAdmissionChargeBinding`, `ApplicationAdmissionChargeSourceCandidate`, `ComposeHelperEquations`, `ComposeModelRecursion`, `ComposeWorkBudgetSource` | 25,143 | 19.53 s |
| `20261130T151615-edeac8c47e91` | Grammar foundation `cab6d89143`: `ScalarPrecedenceRecognition` | 3,874 | 19.42 s |

The retained unsuccessful Lean runs are:

| Run | Failure retained with original outcome | Managed elapsed |
| --- | --- | ---: |
| `20261130T144835-5b453271e393` | Source-certificate spelling before the numeric bridge | 2.57 s |
| `20261130T145236-3d485b6d1a43` | Local source-equation reduction before the numeric bridge | 22.37 s |
| `20261130T145953-747281a8ec7b` | Missing local `let` unfold in `ApplicationAdmissionChargeImports`; subsequent budget repair adds it | 556.58 s |
| `20261130T151026-dc3c12cd649d` | Mixed batch builds budget targets but fails the independent grammar syntax; the fresh budget-only success is recorded above | 123.80 s |
| `20261130T151358-7b9b13f3cd07` | Grammar simplifier/proof issues | 14.51 s |
| `20261130T151508-03bed6cb882e` | Remaining grammar proof issue and deprecated lemma warning | 11.37 s |

Lean runs used CPUs 6–7 with two Lake workers and two Lean threads per process,
except `20261130T151358-7b9b13f3cd07`, which used CPU 7 and one worker/thread
during the review handoff. The events retain the actual reduction reasons.
Failed logs are retained from their run's `reports/` directory; earlier output
snapshots in `previous-evidence/` and `previous-reports/` are not copied again.

## Evidence scope at this checkpoint

The native and Lean designers selected GPT-6 Astra Max; the routine evidence
subthread selected GPT-6.1 Sol High. These are selected launch settings; live
model/effort telemetry and token/cost totals were unavailable. The lead's live
model/effort was not independently exposed. The separately managed Fable 5.2
Max read-only design review of `9cfb5a9553` was still running when this record
was prepared; no result or review acceptance is claimed here.

`implementation-run-index.json` provides compact outcomes, scopes, allocations,
counts and input fingerprints. The exact events are retained once per run;
there are no additional copies of their large input maps. New native artifacts
retain the relevant unit's `.spark`, JSON/SARIF and text reports, rather than
duplicating every unrelated unit or previous report. The existing manifest
covers all compressed bytes. Compression used one process on CPU 0 and no
proof/build/test command was run by this evidence subthread.
All 102 compressed artifacts in the extended manifest were decompressed and
checked against their recorded sizes and SHA-256 digests; document whitespace
checks also passed.

The complete source reader/certificate correspondence, affected caller and
policy checks, complete native/Lean checkpoint, independent implementation
review, later call/initializer/expression-function increments and final delivery
remain outstanding. No new supported-language claim is made by these records.
