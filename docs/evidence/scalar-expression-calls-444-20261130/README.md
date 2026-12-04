# Scalar expression capability evidence

The repaired Linux x86-64 delivery covers the retained compiler proof,
the complete Lean/source audit at `b8d8e04727`, and 879 regression
identities. The December 3 checkpoint described below covered its own proof
snapshot and the preceding 874 identities. Dated sections preserve failed
and successful observations on their original inputs.
[Gemini review repair and final validation](gemini-response/README.md)
[Capability and limits](../../scalar-expression-calls.md#delivery-assurance-and-validation)
[Earlier regression and review records](#final-regressions-rosetta-and-independent-review)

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

## Evidence scope at the first checkpoint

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

## Second bounded checkpoint — 2026-11-30, through 15:45 UTC

This addition is based on primary implementation `419b78a985`; the first
documentation packet was integrated as `95d22e347e`.
It retains completed focused checks and producer discovery. Full source/effects/
concrete-interpreter correspondence, #462–#465 implementation and complete
assurance remain unfinished. The Fable 5.2 Max design review run
`20261130T151703-7557a48130a8` completed at 15:44:43 UTC; its original report
and bounded execution evidence are retained below. This is a design review,
not a final implementation verdict or acceptance.

The updated [native focused record](native-focused-461.md) contains nine green
scopes at the unchanged native source snapshot `9cfb5a9553`. The four additional
canonical single-helper results are verified in the retained managed finished
events and original target `.spark` reports:

| Run | Complete focused scope | Flow / proof | Managed elapsed |
| --- | --- | ---: | ---: |
| `20261130T151732-9bfc9e44f404` | `Silver_Library_Reports.Record_Policy` | 2 / 145 | 286.94 s |
| `20261130T152222-4747113c9082` | `Silver_Library_Reports.Record_OK` | 2 / 155 | 322.44 s |
| `20261130T152748-3555100eda44` | `Silver_Library_Reports.Raw_Record_Policy` | 2 / 1 | 24.68 s |
| `20261130T152815-7b5011989ba6` | `Silver_Library_Reports.Mixed_Record_Congruence` | 1 / 104 | 750.14 s |

Each used five automatic workers on CPUs 0–4. Each of these four inspected
target reports has empty `skip_flow_proof`, `skip_proof` and `pragma_assume`
lists; this statement concerns those records. The earlier parser run's
33 owned entities and 63/433 checks are its whole-unit audit scope. The lead's
reported manual examination of 21 parser helpers is a separate, narrower
inspection; neither number changes the other scope.

Five unchanged caller checks are explicitly scheduled against the final #462
shared-reader contract shape before integration: `Read_Scalar_In_Flow`,
`Read_Counted_Bound`, `Form_Result`, `Read_Form` and `Analyze_Application`.
They have no fresh focused result in this packet. Full output-profile/report
unit coverage and the integrated native checkpoint also remain pending.

Three more pure grammar foundations pass focused builds and axiom audits:

| Run | Target and implementation import | Audited declarations | Managed elapsed |
| --- | --- | ---: | ---: |
| `20261130T152152-b48162488ce2` | `ScalarExpressionRecognition`, proof `8478791520` imported as `12e7c14085` | 3,860 | 24.67 s |
| `20261130T152706-8399a397a97a` | `ScalarArrayExpressionRecognition`, proof `1b71f9caf5` imported as `8aba08cb79` | 3,934 | 18.66 s |
| `20261130T153129-0e443896e966` | `ScalarArrayGrammarFrames`, proof `b31a4327db` imported as `2d723ba0f7` | 6,877 | 20.94 s |

All used CPUs 6–7, two Lake workers and two Lean threads per process, and the
existing allowed axiom foundations. Every raw public reader now uses the common
precedence grammar. These grammar results do not establish the corresponding
effects, concrete interpreter or complete source certificate.

The build `20261130T154136-2a165d2681fc` passes (7.55 s, five workers, CPUs 0–4),
catalogue render `20261130T154224-e290c326d691` passes (9.42 s, one worker, CPU 0),
and `20261130T154307-d63d8d45543a` passes ten tests (19.32 s managed, 15.198 s
unittest elapsed; five workers, CPUs 0–4). These ran on then-uncommitted inputs
subsequently committed in `419b78a985`. Their captured tracked
`src/`, `scripts/`, `tests/` and `catalogue/` input hashes match that commit
where those paths occur in each run's inventory (151, 11 and 216 paths
respectively). These are incremental build/render and focused tests, not a
complete checkpoint or a newly supported feature.

The [updated depth record](native-depth-evidence.md) preserves the failed and
successful 8 MiB measurements and adds their correct boundary: the documented
setup uses **16 MiB on Linux x86_64 and ARM64**, as
[the trusted boundary](../../trusted-boundary.md#L154) already states.
The #461 scalar-grouping test uses a deliberately smaller stack for a specific
input/binary comparison. It establishes neither an 8 MiB requirement for all
routes nor a universal stack bound.

### Original call-interface proposals

`design/call-interface-design-submitted.md` preserves the exact proposal bytes
submitted to the external review; `design/call-interface-design-original.md`
preserves the later final scratch report (SHA-256 beginning `cdabec63`);
`design/call-interface-design-v2.md` preserves its subsequent 16 MiB correction.
The [call-interface manifest](design/call-interface-manifest.json) records the
full hashes, sizes and source paths of all three. They are design proposals,
with unresolved implementation/proof obligations, rather than accepted results.
The submitted review packet has not been changed.

### Expression-function producer discovery for #464

These three managed experimental GNATprove probes use the proposed original
sources in `expression-function-producer/`, serially with one worker on CPU 0.
Their recipe matches the shipped application solver switches: all flow/proof,
level 2, cvc5/z3/altergo, 100000 steps, no timeout, 1000 MiB, no loop unrolling
and no inlining. They are not canonical Silver helper checks, Silver admission
results or complete application assurance.

| Run | Original producer result | Managed elapsed |
| --- | --- | ---: |
| `20261130T154427-0ef009045fd1` | Local expression functions succeed: six flow and five proof records; eleven SARIF checks and no native warning entries. | 6.63 s |
| `20261130T154450-f8ccc9ece78d` | Package expression functions succeed: four Ops termination records; Main has one `operator-reassociation` native warning at `main.adb:6:40` and the matching SARIF open/warning/external advisory. | 8.63 s |
| `20261130T154509-3554011f192a` | Expected producer failure for unused `Bad`: termination is proved, but result range at `main.adb:5:49:VC_RANGE_CHECK` is unproved, with diagnostic `X = -1`. Exit 1 remains a failed run. | 5.18 s |

Original JSON, SARIF, text output, managed inputs/events and failed outcome are
retained. This round selected Astra Max; the evidence work selected Sol High.
Runtime model/effort telemetry and token/cost totals were unavailable. Native
tool duration is not whole-team elapsed time. No proof/build/test command was
run by this evidence subthread; artifact compression used one CPU.

### Completed external design review

`external-design-review/report.md` preserves the review verbatim, and
`external-design-review/inputs/` preserves the exact prompt and five submitted
design/review inputs, including the original interface proposal. Its local artifact
manifest supplies their hashes and source paths. The submitted packet remains
unchanged; the later original/final/v2 proposal variants above are separate.

The review examined source snapshot `9cfb5a9553` under selected, applied and
observed `claude-fable-5-2` with Max effort, affinity CPU 5, and read-only tools
(55 Read, 9 Glob, 22 Grep). It returned success after 1,656.14 s, meaning the
review process completed. The report identifies N1 exponential re-reading in
the proposed dispatch, L1 total-versus-rejecting evaluator interfaces, and L3
competing assignment readings, along with planned obligations and other
findings. The lead owns their interpretation and disposition separately.

`external-design-review/execution.json` retains the minimal execution metadata
derived from the original launch, applied-settings and exit records, without
copying complete settings responses. Vendor-reported review usage is 90 input,
502,439 cache-creation input, 12,618,263 cache-read input and 151,925 output
tokens (including 129,498 thinking tokens), with reported cost $16.6403966.
These measurements belong to this external review only; OpenAI agent telemetry
and whole-team totals remain unavailable. They are not a controlled model
comparison or evidence of implementation correctness.

At this second checkpoint all 154 compressed artifacts and the separately
retained original design/review files were checked against their manifests;
document whitespace checks passed. No complete-feature claim follows.

## Call-free dispatch and checked grouping — 2026-11-30, 16:01–16:14 UTC

The call-free native dispatch snapshot is `1e3300b055`. Managed build
`20261130T160250-904c0a1dc69d` passed in 10.07 seconds. The source was frozen
through the two regression selections below; all 141 captured native source
files in each test input map hash-equal that commit. The installed compiler was
not rebuilt between these runs. The canonical test run also captures its binary
hash. These are focused regressions, not complete feature or suite validation.

| Run | Scope and outcome | Managed / unittest elapsed |
| --- | --- | --- |
| `20261130T161059-07dd52ec79b1` | Failed invocation: a relative selector path was resolved inside the Alire toolchain context. No test executed. | 4.27 s / none |
| `20261130T161119-e9ff89717237` | 74 existing admission tests passed across Boolean arrays/objects, predicates, String/Character, scalar guards, Integer arrays, String assignment and ordinary Integer operators. | 146.51 s / 141.723 s |
| `20261130T161406-fbb5560649dd` | Five new predictive-dispatch tests passed: grouped typed relations; literal/comment delimiters; malformed and wrong-kind payloads; short-circuit flow; exact 4,096-byte Boolean/Integer grouping controls. | 16.25 s / 6.967 s |

Both successful runs used a 16 MiB stack and five managed workers on CPUs 1–5,
leaving the producer's CPU 0 and Lean's CPUs 6–7 available. The 74-test custom
selector and exact selected identities are retained in `call-free-dispatch/`.
It excludes native compile/execute methods and the Rosetta/compiled bounded-prefix
methods; it does not claim full module coverage. The additional canonical tests
are in `tests/test_predictive_dispatch.py`. No nested calls were enabled by this
snapshot. A later source inspection identified a remaining malformed-group
fallback that must be repaired with predictive head-kind dispatch before calls;
passing these cases does not establish absence of repeated parsing for all inputs.

The following incremental Lean checks passed with two workers/threads on CPUs
6–7. These establish model/grammar/effect facts; binding to the final relocated
native source and the complete combined assurance remain outstanding.

| Run | Scope | Declarations | Managed elapsed |
| --- | --- | ---: | ---: |
| `20261130T160105-c5d0e63ccbce` | `ApplicationPackageExpressionEffects` | 27,684 | 19.04 s |
| `20261130T160553-a40723338a7d` | `ScalarPrecedenceCheckedExpression`, `ScalarPrecedenceGroupRuns` | 6,484 | 24.95 s |
| `20261130T160720-78f6a3ff3728` | Group restoration joined to ordinary checked grammar | 6,491 | 21.07 s |
| `20261130T161048-9e7d76160b10` | `ScalarPrecedenceReaderGroups`, all three public modes | 6,715 | 24.09 s |

The last three proof commits `828a97c01c`, `745964ce72`, `2470af36bb` are
integrated as `37285eb04a`, `d122915f7d`, `fd2a6f22e9`. Their ordinary-reader
premises, explicit masks/modes and source-length adequacy remain visible in the
statements. This evidence does not equate those model results with completion
of the final actual-source bridge.

## Typed dispatch and full helper domains — 2026-11-30, through 16:31 UTC

The stronger typed-head classifier and guarded String operand step are in
`5fddc06a9f`. Its build `20261130T162123-968ed63ac660` passes in 7.59 seconds.
The combined 79-test admission selection passes in
`20261130T162248-7cfa84bf4bab`: 153.39 seconds managed, 148.530 seconds in
unittest. This serial test selection used one managed CPU and the 16 MiB stack;
its input inventory includes the installed compiler, sources, tests and the
retained selector in `typed-dispatch/`. The changed native snapshot justifies
the new regression checkpoint. Neither selection is a complete suite or a
nested-call test: calls remain disabled at these snapshots.

The [native helper record](native-focused-467.md) lists seven canonical complete
helper successes on the earlier `1e3300b055` source, with exact counts, policy
and empty skip/pragma-assume results. Later classifier and relation-model checks
also have successful managed outcomes in the
[later focused index](later-focused-run-index.json); their scope must be read
from each captured selector, not promoted to a whole-unit audit. Original
selected-unit `.spark`, SARIF, summaries and logs are retained. The index
contains terminal runs only, and failed Lean attempts retain their failure
status and original failure logs under each run's `reports/` directory.

Further successful Lean checks cover arbitrary-count scalar-flow lookup
(`20261130T161653-da7c7083dbbc`, 6,384 declarations), interpretation across
active and inactive native storage slots (`20261130T162314-817e3753695f`, 8,734),
and exact successful restricted-array-mode transport plus complete counted-bound
results (`20261130T162959-6692f3c4874b`, 9,109). Those commits integrate as
`5493872915`, `f8ee3e6a30`, `fca0478318`. The earlier failed attempts identify
ordinary proof-construction, elaboration and strict-linter repairs; none is
relabeled successful or omitted from the index. Actual-source binding to the
pending flat reader remains open.

There is an important scope distinction in the predictive-preservation proof.
`Valid_Context` can permit synthetic overlapping tables: a String S and a
Boolean array S make `(S) = "x"` choose different historical/predictive readers.
Raw table disjointness is also false under legitimate loop-name hiding. Keep
the new helpers' full declared domains and exact model equations. Preservation
of admitted source must derive the visible binding winner through declarations,
formal masks, loop push/pop and qualified package imports; it cannot assume
global table disjointness or claim equality for every synthetic old context.
This is unfinished proof work, not an observed admitted-program regression.

The separately retained [deep expression-function packet](deep-expression-functions/README.md)
records seven successful producer controls, the large matched search-time
difference, and enriched-context/source requirements. It establishes no new
language support or universal solver fallback.

## Expression-call retained-report capacity — 2026-11-30

The [source account](capacity/source-account.md) and
[initial design](capacity/expression-call-capacity-design.md) derive the
successor counts under the pinned producer routes. The
[capacity ledger](../../scalar-expression-calls-report-capacity.md) records
258,868,079 bytes per package/Main report within the existing 268,435,456-byte
allocation. This is separate from full source semantics, actual-source
correspondence and E2's expression-function discharge argument.

Managed run `20261130T171827-0363a6a5fed7` passes the three arithmetic/schema
methods on CPU 6, with the exact test-file bytes now on the feature branch.
The earlier `20261130T171801-04204e30e7a8` selector ran the complete class in an
unbuilt documentation worktree: the same three passed and two native admission
methods errored for a missing compiler executable. The earlier run stays failed;
the successor is only a focused arithmetic check. Both original input records
and logs are compressed under `runs/` and included in the artifact manifest.
[Terminal outcomes](capacity/run-outcomes.json) retain the managed success's
null return-code field and explicit success outcome.

## Flat call-free reader checkpoint — 2026-11-30, through 16:55 UTC

This bounded #444 / #467 addition retains four previously uncovered completed
native runs. The [helper record](native-focused-467.md) now distinguishes the
two successful typed-head helpers from the failed complete `Read_Relation_Into`
check `20261130T163006-dbc55556891e`. That failed final-policy check remains a
blocker to the expensive integrated checkpoint; its original failure reports
and exact inputs are retained, without repeating the earlier successful files.

| Run | Outcome and actual scope | Managed elapsed |
| --- | --- | ---: |
| `20261130T165000-32dc923e9766` | Success: compiler build of shared numerical grammar/flow-bound relocation and branch-local equality transports at `67a4db6f18`; six automatic workers on CPUs 0–5. | 7.47 s |
| `20261130T165212-1a2c8f27837f` | Success: installed compiler's native catalogue agrees with every prepared JSON value and is byte-identical to the checked-in catalogue; one worker on CPU 0. | 4.81 s |
| `20261130T165242-e292c6c265bf` | Success: 81 selected admission/catalogue tests; 145.841 s in unittest; one worker on CPU 0. | 150.78 s |

All 141 native source files in both the build and test input inventories match
`67a4db6f188bb69a15f82224282125ef892ae693`. The test inventory's 66 captured
test/catalogue files also match that commit. The catalogue command captures its
renderer, catalogue, native catalogue source and installed compiler hash; it
does not capture all 141 sources. The exact commands, input hashes, tool settings,
allocations and terminal outcomes remain in each original event stream.
Successful build/tool finished events have null `returncode`; their native-tool
phase-end events record zero. This is Linux x86_64 evidence only.

`flat-reader/` retains the exact 81-test selector, its selected identities and
the catalogue comparison script. The selector extends the preceding 79-test
selection with two catalogue controls and continues to exclude native
compile/execute methods and the two Rosetta/compiled bounded-prefix methods.
The selected identities agree with the terminal unittest log. The generated
native catalogue is not duplicated: its log records byte equality, and the
checked-in input at the named commit has SHA-256
`87abc1871fe09c2807347db2cf69c4e87c60b4f707278e8b73c28a9304f0abac`.
The lead's native handoff records a 16 MiB test stack; stack size is not captured
by the managed events and is a lead-reported setting.

`native-flat-reader-run-index.json` summarizes only these four terminal runs.
Later partial runs are excluded. The manifest adds 14 deterministic gzip
artifacts containing original events/logs, the failed helper reports and the
three scratch inputs/outputs above; the previously retained files remain
unchanged. Evidence collection used one process on CPU 0 under the host's
eight-CPU allocation, with no proof, build, test or experiment run by this
subthread. Live agent model/effort and token/cost measurements were unavailable.
All 274 manifest artifacts passed decompression, size and SHA-256 verification;
the 81 selected test identities matched the terminal log, and document
whitespace checks passed. These checks inspect retained evidence only.

These examples and focused checks establish neither typed calls nor universal
assurance. Complete helper/caller validation, admitted-source preservation,
actual-source correspondence, full native/Lean assurance and independent
implementation review remain outstanding. The call-free implementation is
still pending the authorized capability's remaining increments.

## Focused call models and native diagnostics — 2026-11-30, through 17:33 UTC

This #444 / #462 / #467 / #468 addition retains fourteen terminal runs: twelve
Lean attempts, one experimental native line diagnostic and the subsequent
failed canonical native helper check. The [native record](native-focused-467.md)
keeps the successful line-5414 assertion/precondition distinct from complete
helper coverage. Canonical `20261130T171223-4a59cf2d1e3d` remains failed with
one unproved false-flow slot equality at `silver_output_profile.adb:5314:21`.
Its later transports, final equality and postcondition proving do not establish
the complete helper contract. Both native inventories match `67a4db6f18`.

The following Linux Lean 4.34.1 focused incremental builds and axiom audits
pass with the existing foundations `[propext, Classical.choice, Quot.sound]`.
They use two managed Lake workers and two Lean threads per process on CPUs 6–7.
Every audited Lean module in the five commit-matched rows has been checked
against both named proof and delivery commits. Durations include managed
overhead; these are neither clean builds nor complete kernel/provenance checks.

| Run | Focused target(s) in `Silver` | Proof / delivery commits | Declarations | Managed seconds |
| --- | --- | --- | ---: | ---: |
| `20261130T165941-a3c0b8d6e7e4` | `ScalarPrecedenceOpeningSource` | `fdb3a4d309` / `1012201106` | 8,899 | 61.95 |
| `20261130T170518-64d91cb21658` | `ScalarCheckedCallOccurrence` | `49fcc7d49e` / `b89d9526ec` | 6,895 | 19.17 |
| `20261130T170755-56baf36ba35c` | `ScalarCallOccurrenceFuel`, intermediate draft | Captured draft hashes only | 6,906 | 18.46 |
| `20261130T171950-570f26a238ef` | `ScalarCallOccurrenceBodies`, `ScalarCallableVisibility` | `1472cac3a9` / `c6d1a40736` | 22,970 | 19.70 |
| `20261130T172233-a025cf7dd833` | `ScalarCallIntegerOperands`, `ScalarCallOccurrencePackage` | `6eb554c24e` / `69bd639689` | 25,086 | 20.19 |
| `20261130T173025-491452eed8e0` | `ScalarCallOperandErasure` | `fc30c1af4c` / `0a9bbab773` | 7,233 | 18.19 |

The opening-reader result concerns its reviewed declaration fragments and
interpreted contract; authoritative extraction from the final original Ada bytes
remains open. The call results establish typed occurrence lookup, written-actual
permutation, adequate-fuel evaluation, visible callable selection and execution
of checked local definitions against their earlier prefix in the Lean models.
The Integer/package row covers operators, subscripts and package functions with
a fitting caller-supplied private frame, including preservation from empty write
effects. The erasure row characterizes successful Integer erasure by an empty
complete call list and preserves interval inference, checked evaluation and
staticness. These model results do not construct the source-derived occurrence
table/frame projection, enable native calls or close original-source semantics.

The intermediate fuel-only run uses earlier versions of
`ScalarCallOccurrenceFuel` and `ScalarCheckedCallOccurrence`; their exact two
draft hashes are in [the focused index](typed-call-focused-run-index.json).
The body-and-visibility run checks their committed versions in its import
closure and supplies the commit-matched fuel evidence.

All six unsuccessful Lean attempts retain their failed terminal outcomes and
original compiler logs. Each used the same two-CPU worker/thread allocation:

| Run | Failed construction or elaboration scope | Managed seconds |
| --- | --- | ---: |
| `20261130T170338-5367ff1cb5c2` | `ScalarCallOccurrence`: unresolved association-arrangement goal | 11.81 |
| `20261130T170841-cec916fbc40e` | `ScalarCallOccurrenceBodies`: empty-prefix proof and strict-linter diagnostics | 448.74 |
| `20261130T171641-59bd7a6b21cf` | Bodies/visibility batch: visibility simplifier recursion and linter diagnostics | 16.22 |
| `20261130T171909-01967cf4eb19` | Bodies/visibility batch: unavailable tactic and remaining newest-selection goals | 13.47 |
| `20261130T172122-e49a6b963011` | Integer/package batch: package-frame equality transport | 40.71 |
| `20261130T172919-64d00a6a2e86` | `ScalarCallOperandErasure`: operator reduction goals and strict-linter diagnostics | 11.63 |

`typed-call-focused-run-index.json` records terminal outcomes, scopes,
allocations, fingerprints and bounded commit correspondence. The manifest adds
40 deterministic gzip artifacts: original events once per run, successful Lean
audits/logs, failed Lean logs, and the two native logs/selected-unit reports.
Previously retained objects and earlier `previous-evidence/` snapshots are not
duplicated. All 318 manifest artifacts passed decompression, size and SHA-256
checks; document whitespace checks passed. Collection and hashing used one
process on CPU 0 with no validation command run by this evidence subthread.
Agent model/effort telemetry, token/cost totals and whole-team elapsed time were
unavailable.

Complete native helper/caller validation, Boolean/reached-flow call integration,
source-derived occurrence/frame construction, expression-function completion,
actual-source correspondence, full native/Lean assurance and independent
implementation review remain open. This checkpoint makes no complete capability
or newly supported-language claim.


## Restart evidence reconciliation — 2026-11-30, through 17:58 UTC

The documentation checkpoint `920dbaf473` had not been integrated at delivery
commit `871c22d010`. Its entire 44-file evidence delta applied cleanly here;
all fourteen original terminal attempts and their source linkage remain.
The capability record already summarized the first two Lean successes, so those
rows are retained without duplication. Five commit-matched Lean scopes in the
preceding table and the Boolean counterpart below were already present in the
delivery history; preserving their evidence requires no proof rerun. The final
expression-actual proof commit still needed integration at the restart boundary.

The [focused index](typed-call-focused-run-index.json) now contains 22 terminal
attempts: the original fourteen plus four Lean attempts and four native attempts.
There are seven commit-matched successful Lean audit scopes in total; the
intermediate fuel-only success remains a separately labeled draft result.
The two additional successful Linux Lean 4.34.1 focused builds/audits used two
Lake workers and two threads per process on CPUs 6–7, with populated caches:

| Run | Focused target in `Silver` | Proof / delivery commits | Declarations | Managed seconds |
| --- | --- | --- | ---: | ---: |
| `20261130T173421-93f515f92dfc` | `ScalarCallBooleanOperands` | `a1dd1f1b6c` / `0298949aa0` | 7,386 | 19.117 |
| `20261130T173752-79abd7206521` | `ScalarCallExpressionActuals` | `f507e9ac87` / not asserted here | 25,382 | 20.539 |

All 55 and 221 audited module input hashes respectively match the named proof
commits; the Boolean closure also matches its named delivery counterpart.
The audits report the existing `[propext, Classical.choice, Quot.sound]`
foundations. These are incremental focused audits, with no clean-build or
complete kernel/provenance claim. Boolean checking and complete typed-actual
model composition still take the occurrence table, source readability and
application-state frame projection as inputs.

Failed `20261130T173322-6eb8cf9bf2d1` (Boolean operands, 11.942 s) and
`20261130T173618-ad7845fb7a94` (expression actuals, 12.356 s) retain failed
terminal outcomes and original construction/elaboration diagnostics. The
successful later runs do not relabel them. The uncompiled source-formal draft
on `3709ee06f3` has no successful audit claimed by this packet.

The [native record](native-focused-467.md#slot-refinement-repair-and-final-complete-helper-success--1758-utc)
retains the first slot-helper candidate's E0007 failure, the successful complete
slot helper, the experimental three-record caller probe and the successful
complete relation reader. The latter finished at 17:58:25 UTC with 2 flow and
157 proof records discharged in 1,152.854 s. All three successful native
inventories match repaired source commit `ded2917441`; they used five automatic
workers on CPUs 0–4. Earlier native complete-helper failures stay failed.
The compiler build and 81 selected regressions at that repaired source remain
pending; their earlier successes cover `67a4db6f18`.

### Completed call-effects design review and lead response

The [raw second review](external-call-effects-review/run/report.md),
[submitted prompt](external-call-effects-review/inputs/prompt.md), three exact
uncompiled draft inputs and [execution summary](external-call-effects-review/execution.json)
are retained under `external-call-effects-review/`. Original launch, activation,
exit records, launcher scripts, compressed stream and stderr are also retained;
the frozen baseline checkout is identified by `67a4db6f18` and is not duplicated.
The [lead response](../../reviews/review-scalar-call-effects-20261130.md)
accepts the required #462 integration dispositions. A1/A2 describe missing
planned joins in uncompiled drafts, rather than defects in current-main
behavior. A3–A5 retain the full-domain proof/consumer obligations, and the
existing alias policy remains in force. Archival and the response do not
implement these joins or validate the candidate integration.

Fable 5.2 Max was selected, applied and observed; the launch enforced CPU 5 and
Read/Glob/Grep only. It completed 17:12:34–17:35:18 UTC, with 47 Read, 18 Grep
and 7 Glob calls. Launcher elapsed was 1,363.727 s. Vendor-reported usage is
80 input, 468,063 cache-creation input, 8,560,533 cache-read input and 133,223
output tokens (116,943 thinking tokens), at reported cost $14.5306746.
These are that review's reported values, not whole-team or OpenAI runtime
telemetry. The metadata retains their original categories and raw values.

### Retention checks and remaining assurance

The existing manifest now covers 350 deterministic gzip artifacts, including
30 added original run/log/report objects and two compressed external-review
streams. The review's separate manifest covers all twelve original packet files;
plain prompt/report/input/metadata bytes are retained exactly. All manifest
objects passed decompression where applicable, byte-count and SHA-256 checks;
all previously retained checkpoint objects remain byte-identical. The original
fourteen index entries remain unchanged. Document whitespace and relative
reference checks passed. Collection and hashing used one process on CPU 6,
without compiler, prover, Lean, test or Claude launches. This evidence worker's
runtime model/effort and token/cost telemetry are unavailable.

These records supplement the existing [service restart handoff](service-restart-handoff.md).
Original-source table construction/binding, package-frame closure, complete
reader source correspondence, effect/alias integration, initializer and
expression-function integration, enriched-context automatic discharge, complete
native/Lean assurance, behavioral coverage, Rosetta reconciliation and independent
implementation/delivery review remain open. No newly admitted construct,
feature-wide success or merge authorization is claimed.

## Resumed focused checks — 2026-11-30, 18:40–19:10 UTC

The [resumed index](resumed-focused-run-index.json) retains 27 terminal build,
test and focused proof attempts after the service restart. Its original events,
logs and relevant unit reports add 96 compressed artifacts to the existing
manifest. The two unsuccessful source-formal elaborations, two failed native
builds and the failed complete `Read_Many_Inputs` check remain failures. This
packet does not include the still-running expression-function producer review.

The repaired pre-restart source builds and passes the 81 selected admission
regressions in `20261130T184024-d9046826157b` and
`20261130T184109-9b1348db1a79`. The typed effect carrier at `257ec7797f` then
passes the complete `Silver_Scalar_Expressions` unit in
`20261130T184623-f2fc693c1281`: 23 entities, 43 flow and 188 proof records.
The subsequent dormant typed reader at `08fd42dd6a` also builds and passes the
81 selected regressions. Calls remain disabled at these checkpoints; these
results do not exercise the new call-bearing admission paths.

The strengthened reader snapshot, committed as `2322b9a409`, has
`silver_output_profile.adb` SHA-256
`377c5ff3d8f22836dabe70c3ff93cbb900640db0662d741b5e3b19e9b37bdc26`.
Complete checks of `Binding_Read`, `Read_User_Call`, `Call_Value`,
`Read_Function_Input`, `Read_Input_Step` and `Input_Tail_Model` pass. Their
scopes, counts and exact native inventories are in the index. The next helper,
`Read_Many_Inputs`, fails in `20261130T190421-47f2c316909d` after 319.036 seconds
at its final `Tail = Input_Tail_Model` assertion, line 7221. Its report and
diagnostics are retained; the failure requires diagnosis and repair before
integrated assurance. Earlier helper successes do not cover this failed fold.

Seven focused Lean audits pass on the original-source call work. Every audited
module input was compared to its integrated delivery commit, not merely the
new target file. The index records those matches and the exact module lists
remain in the retained audit evidence:

| Target in `Silver` | Delivery commit | Audited modules |
| --- | --- | ---: |
| `ScalarCallSourceFormals` | `56f96560ff` | 125 |
| `ScalarCallSourceHeader` | `2a8fc0dd4a` | 126 |
| `ScalarCallWrittenAssociation` | `f004cea0d5` | 127 |
| `ScalarCallOriginalSpans`, `ScalarCallSourceInputs` | `c35d66a344` | 129 |
| `ScalarCallOriginalReading` | `699ea66249` | 130 |
| `ScalarCallBodyDeclarations`, `ScalarCallSourceTable` | `4421654392` | 234 |
| `ScalarCallReachedExecution` | `175f62b7eb` | 239 |

These are incremental Linux Lean 4.34.1 builds and fresh focused axiom audits,
using two automatic workers/threads on CPUs 6–7. They establish original
call/selector/punctuation spans, written-input permutation, nested occurrence
table lookup and evaluation in the reached application/package private frame.
Concrete typed-payload grammar and source/semantic declaration identity remain
premises to be discharged in the full source connection. Neither this table nor
the focused native checks establish complete #462 assurance.

Native checks used five automatic workers on CPUs 0–4; the external reviewer
reserved CPU 5. Actual live proof/compiler/reviewer thread affinities were
checked within guest CPUs 0–7 after restart. Evidence collection used one
managed worker in `20261130T191131-289a43c85a12`, and checked decompression,
byte counts and hashes for every added artifact. The OpenAI proof threads
selected GPT-6.2 Astra Max; their runtime model/effort telemetry and whole-team
token/cost figures were not exposed. No complete native/Lean run, newly
supported construct or merge readiness is claimed by this checkpoint.

## Reader repair and initializer foundation — 2026-11-30 19:23–19:35 UTC

The failed multi-input assertion above is repaired in `9fa3f5389e`. The model
and executable reader now share the same packed seen-slot successor operation,
`Mark_Input`. Computing two independently encoded array deltas had left the
recursive model equality unproved. The original complete failure remains
failed; the further experimental attempt `20261130T191811-664ec2619df9` also
failed. The selected assertion passes in `20261130T192418-5f80a79f79cf`, followed
by these complete canonical helper checks:

| Complete entity in Silver_Output_Profile | Managed run | Flow / proof |
| --- | --- | ---: |
| Mark_Input | `20261130T192347-1cca633abe69` | 2 / 2 |
| Input_Tail_Model | `20261130T192444-821998afe04c` | 2 / 15 |
| Read_Many_Inputs | `20261130T192540-a063dfd11602` | 2 / 33 |
| Resolve_Function | `20261130T192739-83dfd7edaf75` | 4 / 13 |
| Input_Association | `20261130T192835-e7feab994058` | 2 / 7 |
| Package_Association | `20261130T192912-63fbd8e19d03` | 2 / 6 |
| Read_Boolean_Leaf | `20261130T192944-88013385dd3f` | 4 / 19 |
| Boolean_Component | `20261130T193058-415981d00ee7` | 2 / 14 |

Each captured native source inventory matches that commit. These runs use the
canonical final solver options and five automatic workers on CPUs 0–4. They
cover the named helpers, not the entire newly changed reader family or the
complete feature.

The subsequent initializer foundation `7b0a27f2e2` changes the physical array
cell table to interval pairs while retaining singleton aggregate admission at
that checkpoint. Its build `20261130T193241-9870d9435284` passes, and the complete
array-bindings unit in `20261130T193316-b99634699a96` passes 25 flow and 122 proof
checks over 15 entities. Its captured native sources match `7b0a27f2e2`.
General call-bearing initializer routing and declaration-order semantics still
require their own focused checks.

Lean run `20261130T193037-2fcbc574544d` passes the nested-original reading and
declaration-order summary execution targets, integrated as `b1644341f0`.
All 266 audited module source hashes match that commit. The incremental build
took 7.830 seconds and fresh audit 2.999 seconds, on three workers/threads,
CPUs 5–7. These results derive nested-call occurrence tables and sufficient
source-length fuel and evaluate against reached application globals; mixed
operator/call grammar and complete endpoint connection remain outstanding.

Lean run `20261130T193501-f9d2bb96281b` passes the initializer-cell hull and
snapshot containment target, integrated as `a0659c1d5d`. All 24 audited module
source hashes match that commit. It uses one worker/thread on CPU 5, after the
source proof worker returned to CPUs 6–7. The two earlier local elaboration and
linter failures are retained as failed, followed by a passing preliminary audit
and this final pass with the one-cell update lemma. The ordered heterogeneous
declaration evaluator and native/source bridge are still required.

The [run index](resumed-1935-run-index.json) records exact scope, outcomes,
allocations, elapsed definitions and input comparisons. Original events, logs
and relevant native reports are retained under `runs/`, with uncompressed
hashes and original paths in `artifact-manifest.json`. Retained files were
decompressed and compared byte-for-byte during collection. Reused prior native
reports that accompany a focused run do not enlarge its selected scope.
No complete native/Lean checkpoint or final implementation review is claimed.

## Sample execution and mixed Integer reading — 2026-11-30 19:41–19:45 UTC

The three planned Rosetta candidates pass managed application proof, build,
independent report audit and exact output in `20261130T194105-08623043886e`.
The [task review](../../../rosetta/assessment-scalar-expressions-20261130.md)
records source commits, counts and scope. Original sources, all selected
application-unit reports, runner, outputs and hashes are retained in
`rosetta-focused/`. Their sample success does not establish universal assurance
or add a supported mapping before final capability validation.

`20261130T194226-3160e70bdcc2` passes the focused mixed Integer grammar target
`Silver.ScalarCallMixedSigned` on two workers/threads, CPUs 6–7. All 270 audited
module source hashes match integration `825ed14bee`. This proves ordinary
operator/token, grouping, `abs` and sign readings around a primary grammar,
with disjoint call occurrences and source extents. Concrete primary/Boolean
grammar instantiation and endpoint integration remain open.

Five updated legacy regression methods pass in
`20261130T194436-8a8a4d9ff87e` (20.102 seconds unittest elapsed, five managed
workers on CPUs 0–4, 16 MiB soft stack). They replace superseded whole-RHS-only
expectations with the intended initializer, return and expression-call rules;
unsafe declared-result arithmetic, closed local frames and direct/nested reads
of procedure outputs remain negative controls. This focused result covers the
test changes in `83a7017fa2`, not the complete suite. The managed events and test
log retain the selected method identities and actual inputs. The source bytes
for the executable remain `c3983faa0e`; later edits in this checkpoint affect
proofs, tests, samples and documentation only.

## Initializer, expression-body and concrete-reader checks — 19:46–20:07 UTC

The [continued run index](resumed-2008-run-index.json) records 66 completed
managed attempts from 19:36 through the 20:05 launches: 36 successes and 30
failures. The failures comprise one native build attempt before its missing
ghost-call arguments were repaired, and 29 focused Lean construction/elaboration
failures; they remain failures. Existing records are referenced without replacing
their outcomes. The manifest adds 201 original event/log/report artifacts, each
compressed and checked against its original bytes. Native source inventories in
all eleven canonical proof runs in this index match `c3983faa0e`.

| Canonical native scope | Run | Flow / proof | Managed elapsed |
| --- | --- | ---: | ---: |
| `Function_Result_At` | `20261130T194156-d4f817b8f920` | 2 / 6 | 36.869 s |
| `Expression_Body` | `20261130T194237-b65548c780a2` | 2 / 9 | 47.220 s |
| `Function_Return` | `20261130T194327-ec8c1dabde2d` | 2 / 8 | 42.942 s |
| `Initialization_Context` | `20261130T194651-79e294879706` | 2 / 0 | 25.526 s |
| `Integer_Initializer` | `20261130T194720-617afb7a5f54` | 2 / 7 | 50.994 s |
| `Boolean_Initializer_Model` | `20261130T194814-798bdd9f97a3` | 2 / 7 | 72.899 s |
| `Boolean_Initializer_After` | `20261130T194930-66522a47d5d2` | 3 / 9 | 119.083 s |
| `Scalar_Declaration_At` | `20261130T195132-98868d531b99` | 2 / 23 | 262.323 s |
| `Boolean_Declaration_At` | `20261130T195557-80e6fe4f2d38` | 4 / 39 | 471.564 s |
| Whole `Silver_Scalar_Expressions`, 23 entities | `20261130T200500-32e2dd22e5be` | 43 / 188 | 42.321 s |
| Whole `Silver_Catalogue`, 8 entities | `20261130T200545-95567ba6895e` | 6 / 27 | 66.897 s |

These runs use five managed workers on CPUs 0–4 and the canonical focused
policy. This is complete coverage of the named helper/unit scopes, not of all
changed compiler helpers. The native inventory additionally checks source-level
contracts, ghost bodies and expression functions: compiled call edges alone
miss the `Boolean_Initializer_After` postcondition's reference to
`Boolean_Initializer_Model`. The remaining output-profile work will use one
canonical containing-unit check after the interval aggregate reader and two
previously difficult shared readers pass their current complete contracts.
Affected library-report callers also remain to reconcile. No integrated native
checkpoint has started.

| Focused Lean scope | Run | Audited modules / declarations | Integration |
| --- | --- | ---: | --- |
| Concrete Integer primaries, original input grammar and reached execution | `20261130T195246-68809129796b` | 275 / 29,823 | `cbb67bcd3e` |
| Heterogeneous ordered declarations, String/Character and array snapshots | `20261130T195607-165ae84df828` | 242 / 28,023 | `836429c4c2` |
| Boolean comparison/logical tokens and reached outgoing flow | `20261130T195955-80fe5577283e` | 279 / 29,996 | `b5667a92bc` |
| Fresh Main/closed-local/package entries and original Integer declaration rows | `20261130T200227-1635470088ce` | 282 / 30,529 | `ec3bffbaa5` |

Every captured audited module hash in these four runs matches its listed
integration commit. These are incremental focused builds with fresh axiom
audits, using CPUs 6–7 for concrete readers and CPU 5 for initializers. They
preserve the original allowed foundations. The original-row theorem still has
explicit source grammar, scope readiness, placement and declaration-containment
premises; their concrete admission/reader instantiation and the final program
endpoints remain unfinished. The later 20:03 initializer success contains a
subsequent Boolean extension and is retained separately, without attributing
those bytes to `ec3bffbaa5`.

Maintained package expression-function regression
`20261130T200354-3439465df854` passes the actual original-source proof, build,
report audit and expected output ` 6 14\n`. Its test is committed as
`4bb7135d04`: `Snapshot` calls `Twice(Read)`, Main captures the initial value,
and a subsequent state write changes the later call's result. It complements
the initializer snapshot tests, rather than replacing their complete run or
the universal proof.

## Native coverage preflight and focused reuse

`native-coverage-preflight/` retains the diagnostic inventory, supplemental
source-level dependency walk, applicability comparison and their scratch
producers. The inventory compares authorization `91bc7c0074` with frozen native
implementation `c3983faa0e`; its run census stops at 19:55 and therefore omits
later successes above. It is a planning aid for complete-contract coverage,
not proof evidence by itself. Source-level contracts, ghost bodies and constants
add dependency edges missing from compiled `.ali` call records. The planned
output-profile containing-unit check must account for all 329 current source
subprogram names plus the package entity; its report remains outstanding.

The lead accepts the six retained focused results named in
`native-focused-applicability.json.gz` for this native snapshot: the complete
scalar and array-binding units, and `Record_Policy`, `Record_OK`,
`Raw_Record_Policy` and `Mixed_Record_Congruence`. The comparison verifies their
original successful raw reports, canonical options/tool identities, unchanged
non-Ada captured inputs and every differing native input. The scalar and array
units have unchanged complete native dependency closures. The report helpers'
closure changes only in the array-binding unit, which it imports exclusively
through the unchanged function/procedure formal `Type_Id : Type_Count` fields.
That subtype, `Max_Types`, and its `Max_Source_Length` bound are unchanged;
the changed element table, hull and read functions are unreferenced by this
closure. The source inspection and exact compared hashes are retained in the
applicability record. This preserves applicable full-helper results without
claiming that the earlier full input inventories equal today's entire project.

Four affected report consumers—`List_From`, `Raw_List_From`,
`Mixed_List_Items_Congruence` and `List_OK`—still require their current canonical
checks. The three high-risk output-profile helpers, containing-unit coverage,
complete native audit and final Lean/source checkpoint remain mandatory.
No helper is accepted on a failing-line-only or inlined-caller result.

## Reached-flow and interval-cell source joins — through 20:24 UTC

The [next focused index](resumed-2024-run-index.json) retains 18 completed
attempts after the preceding census: seven successes and eleven Lean
construction/elaboration failures. Each failure keeps its original log and
outcome. The five successful Lean scopes below used incremental builds and fresh
axiom audits; every captured audited module hash matches the listed integration.

| Focused source/model scope | Run | Audited modules / declarations | Integration |
| --- | --- | ---: | --- |
| Physical group-marker scan and typed operand classification | `20261130T200652-d3e2a4e0e264` | 286 / 30,433 | `f9b0245334` |
| Boolean/aggregate declarations and component versus joint occurrence tables | `20261130T201107-c7b02f57aee6` | 288 / 30,822 | `160112d170` |
| Inherited condition readings and Integer/Boolean component grammar | `20261130T201244-0c76c556494a` | 288 / 30,496 | `9537fa8fbd` |
| Inherited relations in reached short-circuit flow | `20261130T202003-345667c025e0` | 289 / 30,548 | `bda6366a53` |
| Stored interval-cell projection, physical hull agreement and singleton conservation | `20261130T202021-2f6626901af3` | 81 / 9,117 | `1187245ae8` |

The canonical complete `Array_Values_At` contract passes
`20261130T200726-8f77edb52e68`: 2 flow / 64 proof, 842.902 seconds. The
ten loop-initialization and ten invariant-preservation checks, six assertions
and full postcondition pass. `Read_Many_Inputs` then passes its full contract on
the same interval-cell native snapshot in `20261130T202133-e301ab27dc6a`:
2 flow / 33 proof, 127.710 seconds. Both use five workers on CPUs 0–4;
the source and initializer focuses retain CPUs 6–7 and CPU 5 respectively.
The third high-risk reader, `Read_Relation_Into`, remains running at this cutoff.

The reached-relation theorem invokes the inherited reader using the flow from
the actual left result and logical operator. Its currently proved premises still
use the old scalar overlay invariant. Native `Reads_Flow_Bounds` and `Bare_Target`
also refine immutable non-singleton snapshots; the old Lean refinability and
immutable-overlay predicates do not yet represent that case. The source worker
owns their generalization and affected proof callers. The interval-cell projection
separately handles stored and symbolic array metadata, partial/inactive pools and
arbitrary endpoint ordering within machine bounds; concrete ordered declaration
and header traversal remains in progress.

The legacy function `Definition.result : Actual` and initializer fields cannot
directly contain the new mixed calls. The declaration workers are constructing
source-ordered callable prefixes over the existing `Occurrence.Bodies` interface
and proving its `SameDeclarations`/`Body.Sound` laws, so earlier new-style bodies
can be selected without a second call interpreter or an assumed self-soundness
premise. The source-derived construction, #469 assignment reading, expression-body
producer/source bridge and complete endpoints remain required. These focused
results are not final assurance or a feature-completion claim.

## Immutable snapshots, text operands and expression bodies — through 20:45 UTC

The [next focused index](resumed-2045-run-index.json) preserves eighteen terminal
attempts: nine successes, eight failures and one interruption. Its 44 added
compressed artifacts retain the original input inventories, outcomes and logs;
failed Lean logs include the runner's `reports/0/` copies. Earlier artifacts are
unchanged. The lead compared every captured audited module with the exact
checked commit below, without rerunning a successful proof.

| Focused scope | Run | Modules / declarations | Checked commit; delivery integration |
| --- | --- | ---: | --- |
| Ordered declaration cells and generic earlier callable bodies | `20261130T202704-86107797f947` | 291 / 30,930 | `bcca8d5c51` |
| Shared text operands and reached byte-store projection | `20261130T203333-d6b0da164303` | 289 / 30,896 | `2d75db98b3` |
| Mixed expression-function results and fresh invocation frames | `20261130T203659-7d8b696a2106` | 286 / 30,809 | `f20c9841c4`; `1ee2f91103` |
| Original String/Character syntax and ordered Integer components | `20261130T203939-96bc3ddcb06d` | 290 / 31,183 | `e721ebc9af`; `431c09da55` |
| Body text comparison length and byte evaluation | `20261130T204118-933416033108` | 93 / 10,377 | `5f1cbf3730`; `0960f6adb1` |
| Immutable interval refinement and affected flow consumers | `20261130T204134-d1b7ae5251a8` | 408 / 34,788 | `67c6941cac`; `fadf6ce6be` |

These Linux Lean 4.34.1 results use incremental builds and fresh imported-module
axiom audits with the existing three foundations. Initializer and expression-body
checks used CPU 5, one worker and one thread; the flow checks used CPUs 6–7,
two workers and two threads. The first expression-body focus reused a separately
copied initializer cache from successful run `20261130T203333-d6b0da164303` at
`14ef262367`, retaining Lake metadata and object sidecars. Its original tested
parent predates the shared text extraction; its full closure is verified here
against `f20c9841c4`, not asserted to equal the later integrated closure. The
next substantive body target must check that combination. The original seed
record is retained as `expression-body-cache-seed.json`.

The immutable-flow change separates writability from guard refinement. Readonly
declaration snapshots with non-singleton intervals can be refined; singleton
declarations retain their prior exact readings, and lexical loop indexes retain
the existing empty-range allowance. Failed broader run
`20261130T202751-10ddba5dfa28` found local loop/body proof transport errors.
The two repaired targets passed `20261130T204024-faa3b4b3de91` before the
six-target downstream audit above. Neither run changes native inputs or weakens
the admitted domains. The actual `Reads_Flow_Bounds`, `Bare_Target` and
`Valid_Flow` source bridges remain to be checked.

The text proofs recover ordered Image/index/slice components and original
group extents, and evaluate body comparisons against reached byte stores and
affine length summaries. They do not yet instantiate every successful native
text reader. The expression-body proof checks mixed Integer/Boolean results
over all fitting invocation arguments; source-ordered callable construction,
actual headers/formal layout, package frames, producer bindings and final
endpoints remain unfinished. No new self-soundness premise is accepted.

Native implementation remains `c3983faa0e`. The complete relation-helper check
is still active at this cutoff. Its queue includes both maintained initializer/
expression-function test modules (17 methods, including the new guarded
snapshot/text comparison test), four report consumers and complete
output-profile containing-unit coverage. None of those pending results is
claimed here. The complete native and Lean assurance checkpoints have not
started; PR #466 remains draft.

## Native helper recovery and source links — through 21:40 UTC

The [focused index](resumed-2140-run-index.json) retains 54 terminal attempts
since the preceding cutoff, including the earlier-starting failed relation run
`20261130T202344-6b07075836e2`: 25 successes and 29 failures. It supersedes the
narrower [21:23 index](resumed-2123-run-index.json) without changing earlier
artifacts or outcomes. Compressed run files retain original inventories, logs
and audit results; the manifest gives the original byte count and digest.

The native termination-rank repair is `040a1881f3`. The complete
`Read_Relation_Into` contract passed in `20261130T205155-9b3ee3c85576`
(2 flow and 168 proof checks; 952.057 seconds). Compiler build
`20261130T210756-9f20a8c50dad` passed. The first 17-test attempt,
`20261130T210810-008ae447e585`, executed all methods successfully but failed its
final input-stability audit because Lean files were integrated during the run.
It remains failed. The frozen rerun `20261130T211127-e534a33e4eef` passed all
17 methods and its input audit in 53.363 managed seconds. Four focused native
report-consumer checks also passed. The output-profile containing-unit check
`20261130T211729-e7b57117a8fc` remains active and is not counted as terminal
evidence here; it is still narrower than complete project assurance.

The new Lean source/model results include original text comparisons, reached
Boolean chains and relations, first-match private-state read effects over raw
metadata, original expression-function headers/local invocation, and initializer
declaration rows. They remain focused results on their recorded inputs:

| Scope | Successful run | Checked commit; delivery integration |
| --- | --- | --- |
| Original expression-function headers and formal layout | `20261130T211002-48625b7f4214` | `8729f2ca1f`; `ee44ad12b0` |
| Persistent package addresses and stored local slots | `20261130T211040-d5a109262c06` | `26f9df3760`; `c03712d9c2` |
| Original text comparisons | `20261130T211151-7f868fdf14f9` | `45179ed457`; `8ca62eceaf` |
| Reached text reader | `20261130T211430-84a25e0801b5` | `f196144b01`; `400855703d` |
| Text-comparison occurrence-table preservation | `20261130T211614-a18ef22e6118` | `3921977853`; `45d55613d0` |
| Original local declaration and invocation | `20261130T212043-ee62d13fb9f3` | `319a0d337d`; `1794ca3a43` |
| Argument fallback and original scalar declaration rows | `20261130T212218-f303ff2f9299` | `53f1b8f1bc`; `7065b19c02` |
| Reached Boolean chain | `20261130T212345-7d490ee04235` | `6bd235a6f9`; `894d317a8f` |
| Actual read-effect signatures, contracts and expression bodies | `20261130T212425-f1c752aac545` | `db53695a1e` |
| Reached text relation and inherited length dispatch | `20261130T213058-c028fb24a64a` | `bd808137d9`; integration pending at cutoff |

The initializer worker compared all 295 and 296 audited modules with the two
checked commits. Six imported flow/Boolean modules differ in the combined
delivery tree: `PredicateConditionAdmission`, `PredicateConditionValidity`,
`PredicateFlowInvariant`, `PredicateFlowOverlay`, `PredicateFlowStorage` and
`ScalarCallBooleanOperands`. The next delivery checkpoint must include these
initializer targets; their worktree passes are not represented as final-tree
checks. The read-effects source audit checked 59 modules and 13,003 declarations,
with the existing allowed foundations, after rebuilding the actual scalar spec
and body certificates. Its input digest is
`c292ff5ff93907b79a5f9eec77578dcc025a571a354e297da972075a721fdfd4`.

The shared host allocation remains eight guest CPUs. Native verification uses
0–3, lead focused work uses 4, initializer/expression-function checks share 5,
and the expression/Boolean stream uses 6–7. An actual process/thread affinity
inspection confirmed active Lean and solver processes remained in their assigned
sets. Selected proof-worker settings are GPT-6.2 Astra Max; live runtime model
telemetry and whole-team cost remain unavailable.

The remaining work is source-correspondence integration, including interval-cell
native array helpers, the five-field scalar result and relocated output-profile
readers, actual declaration/package dispatch, concrete read/alias effects and
original-source endpoint closure. Complete native and Lean assurance, complete
applicable regressions, final Rosetta metadata and independent implementation
review remain required. PR #466 remains draft.

## Full scalar-result source and package dependencies — through 22:00 UTC

The [updated focused index](resumed-2200-run-index.json) contains 83 terminal
attempts in the same resumed window (34 successes, 49 failures); it includes the
prior indices and keeps every failed status. The native containing-unit run is
still active and excluded from these terminal counts.

Two lead checks now close the retained scalar package's new representation and
its private-state identity link:

| Scope | Run | Audited modules / declarations | Delivery commit |
| --- | --- | ---: | --- |
| Native object-read bits and semantic package-frame identity | `20261130T214113-3bdbeee64601` | 202 / 24,019 | `0a83c29e4c` |
| Full scalar result and retained actual scalar-package source | `20261130T215232-e5155a85fc02` | 181 / 27,934 | `ec10f10970` |

Both are incremental Linux checks with a fresh axiom audit and the existing
three foundations, on CPU 4 with one worker/thread. The frame input digest is
`102a96ed35f8e4c37e8c244ab631f3df3d60f3dcfbd8a20d40802076a49e179d`;
the package input digest is
`9f7c6938679e33b7c0f24469b695926ecc809bb0e03c251c2708af65f8ff9e0f`.

The first frame attempt rebuilt dependencies for 652.660 seconds before failing
on Boolean simplification, explicit rewrite arguments and unused-simp checks.
The warm repair passed in 19.325 managed seconds. The full package audit took
326.269 managed seconds; earlier attempts retain their failures. Repairs addressed
proof case selection, a malformed match alternative, an unavailable tactic and
the missing `Init.Data.Repr` unfolding import needed by kernel token equality.
The intermediate builds of typed bodies and model equations do not substitute
for the final successful actual-source/audit result.

The full result keeps the prior value/interval result as an explicit projection
and adds the native read-effect field. It checks Character-valued unary dispatch
(including `abs`), literal/binary/closing equations and complete result clauses,
full array-attribute execution, the actual five-field record and Invalid value,
all retained declarations and thirteen retained header clauses. The source
witness also consumes the environment, reference, openings and read-effects
checks. It does not claim correspondence for the readers relocated into
`Silver_Output_Profile`; their old source checks remain pending replacement
with the actual new reader witness and affected endpoint callers.

The array source repair `9ce8efd9df` is integrated as `2a0edd28be` after run
`20261130T213947-c57c7bd56a45` passed 37 modules / 6,539 declarations on its
recorded worktree. It covers the raw endpoint-pair storage, Cell_Bounds, read
fallbacks/hulls and strengthened headers. Its broader scalar focus exposed an
obsolete old-reader theorem: an atom/group-only reader cannot equal the new
precedence reader on ordinary `1 + 2`. That theorem and its consumers must be
replaced; no source check is waived.

The expression-function dependency audit `20261130T215502-ed1cbedc10bb` passed
450 modules / 44,020 declarations, covering `ApplicationPackageScalarReadIdentity`,
`FunctionDeclarationModelContracts` and `ScalarExpressionFunctionSource`.
Checked commit `2c9ef8d505` is integrated as `4a556b0cf3`. This remains evidence
on the captured worktree inputs and excludes the still-developing package
completion/producer modules. Original Boolean leaves also passed in
`20261130T214814-f9a3fdfb1b09` (311 modules / 32,117 declarations), integrated
as `2f957c83e2`.

The read-effect collector's source/semantic connection, concrete declaration and
package completion, relocated readers and their old consumers, producer/check
inventory and final endpoint closure remain in progress. Complete native/Lean
assurance, complete applicable regressions, final Rosetta updates and independent
implementation review remain outstanding. These are necessary delivery work,
not deferred follow-ups. Selected proof-worker settings remain GPT-6.2 Astra Max;
live runtime settings and whole-team cost are unavailable. Source and solver
processes remain within guest CPUs 0–7.

## Concrete read footprints and initializer integration — through 22:27 UTC

The [22:25 terminal index](resumed-2225-run-index.json) extends the same resumed
window to 117 terminal attempts: 50 successes, 66 failures and one interruption.
These totals include the earlier indices. The interrupted package build had
already emitted local proof diagnostics; its retained status is not a success.
The native containing-unit proof and isolated full Output_Profile certificate
build were still active at this cutoff and are excluded from these totals.

| Focused scope | Run | Audited modules / declarations | Delivery commit |
| --- | --- | ---: | --- |
| Concrete mixed root/actual read collector and union algebra | `20261130T220034-985e8d9f17ed` | 247 / 27,262 | `d3afa43d64` |
| Original Boolean initializer rows, physical array bridge and scalar denotations | `20261130T220555-a82e9cea571e` | 308 / 34,922 | `2a84042cff` |
| Source-selected package expression completion | `20261130T220911-bc52196f8ec8` | 477 / 41,730 | `7ebd7e984f` |
| Scalar/Boolean frame address and read-bit equality | `20261130T221157-f5fc9af8221e` | 248 / 27,283 | `e11ba07148` |
| Concrete semantic-cell footprint coverage | `20261130T221434-ae2f83dc388a` | 249 / 27,345 | `29c654b2e1` |
| Earlier-function prefix execution locality | `20261130T221545-50d4d4fa384c` | 477 / 41,747 | `3fdb7d0c7e` |
| Mixed-operand execution locality | `20261130T222048-4689a8b65efa` | 250 / 27,405 | `7dbcad705f` |
| Concrete scalar initializer execution and written aggregate checks | `20261130T222204-ede20a7e76d4` | 301 / 31,750 | `5720bcdf15` |
| Complete nested-call-table execution locality | `20261130T222240-0d28acf57bc3` | 300 / 31,591 | `460bf8748a` |

The complete call-table result uses the existing finite-fuel evaluator and the
checked earlier-function prefix. It derives equality of results when the two
private frames agree on the concrete mixed footprint, including every written
nested actual; it does not assume an arbitrary whole-operand effect theorem.
The package-specialized execution theorem explicitly requires scalar-only array
shape, which the actual closed package header/reader must establish. Generic
occurrence-table well-formedness alone is insufficient. The new endpoint
instantiation and original stored-mask/source connection remain work in progress.
The earlier-callee summaries are induction hypotheses over previously checked
bodies, not user-supplied facts or new trusted axioms.

The source worker also checked full-result equations and exact extracted source
fragments for the relocated Integer phases and Binding_Read/Call_Value. Those
fragment results (`20261130T220103-ac2254d9bf1f` and
`20261130T220458-6ac5e5eeb785`) do not yet establish the shared whole-file extraction;
the authoritative Output_Profile certificate/witness is being built once in
`tmp/output-reader-certificate-462` under the managed runner. The ordinary
precedence recurrences now pass scalar-only, metadata and all table-read-mode
checks, including source-length fuel saturation, in runs
`20261130T221946-1099d892066f`, `20261130T222234-032568bf5869` and
`20261130T222335-c974d487d461`. Their replacement actual-source endpoint is still
pending; no failing source check has been waived or replaced by a pin alone.

After integrating the initializer rows/aggregate checks, delivery run
`20261130T222543-c329cfae16d5` passed the combined targets
`ScalarInitializerSourceExecution`, `ScalarInitializerSourceAggregateChecks`,
`ScalarInitializerSourceBoolean` and `ScalarCallReadEffectCalls`: 315 modules,
32,470 declarations and 54.139 managed seconds on delivery `5720bcdf15`.
This reconciles the dependency differences previously recorded for the initializer
worktree results. This later run is outside the 22:25 terminal-index cutoff and
will be retained in the next packet extension.

All these results are incremental Linux checks with a fresh axiom audit and the
same three foundations. The successful full call-table check took 128.422 managed
seconds, including 109.989 seconds rebuilding its imported dependency closure;
its own module built in 1.1 seconds. Local failed attempts retain their recorded
proof elaboration/simplification errors. The Boolean header repair passed at the
existing default heartbeat limit after factoring the duplicated cursor proof.

The selected worker settings remain GPT-6.2 Astra Max. The host's eight-CPU
allocation is enforced by inherited per-thread affinity: native 0–3, lead 4,
initializer/package rotation 5, isolated source certificate 6 and remaining
reader work 7. Actual process/thread inspection found no process outside these
assigned sets. Complete native/Lean assurance, final source/producer/endpoint
joins, applicable regression coverage, final Rosetta metadata and independent
implementation review remain necessary before delivery.

## Signed/array reader integration and review checkpoint — 22:40 UTC

The [22:40 terminal index](resumed-2240-run-index.json) extends the same resumed
window to 132 terminal attempts: 55 successes, 76 failures and one interruption.
It includes earlier indices; these are mostly small focused elaboration attempts,
not complete feature checkpoints. Failed and experimental attempts retain their
actual status and scope. The native containing-unit, full Output_Profile source,
package-entry dependency build and Claude review were still running at cutoff.

`20261130T222918-3ad2a5b7d1b3` passed the watched-object/private-mask coherence
target (249 modules, 19.772 managed seconds). All 249 captured module files match
the delivery branch at this checkpoint. The three relocated group bodies passed
their focused source-fragment check in `20261130T222914-ca9a8624ef69` (98 modules,
63.633 seconds), integrated at `5657d89fd3`. Its 97 delivered module files match;
the remaining module is the temporary extracted-fragment target.

`20261130T223543-38adfd571096` passed the signed-term and five-field array-atom
models and their exact source-fragment targets (126 modules, 14,101 declarations,
83.208 managed seconds), integrated at `908c34dc72`. All 124 delivered module
files match the captured inputs; two temporary fragment targets are outside the
delivery source inventory. The array model forwards the raw initializer cells,
elaboration flag and no-elements subscript mode, preserves the subscript read
effect, and derives the inherited reader projection for singleton cells. The
signed reader preserves the directly negative Integer minimum exception at the
end of a multiplying term. These fragment checks still await the authoritative
whole-file witness and final reader endpoint joins.

Claude Fable 5.2 Max began a read-only review of read effects, private-frame
execution locality and the proposed package-source joins at frozen
`e8f58dd39677c4aa338d2c8bab342bca1e7608f5`. The launcher confirmed the applied
model/effort before submitting the prompt. No review verdict is claimed here.
The selected proof-worker setting remains GPT-6.2 Astra Max; live lead settings
and whole-team cost are unavailable. Process/thread inspection confirms host
detection of eight CPUs and every inspected native, Lean and Claude thread
within its assigned subset of guest CPUs 0–7, with no exceptions.

## Read-locality review and watched-input repair — through 22:55 UTC

The completed [read-only review and implementing response](../../reviews/review-scalar-read-locality-20261130.md)
retain the exact frozen target, original report and confirmed Fable 5.2 / Max
settings. The reviewer found no false helper theorem or circular premise, and
identified three required joins. F2's unwatched-mask bridge is repaired at
`c8b2d07cbc`; F1's ordinary-caller locality bridge and F3's immutable package
seeds remain in progress with the package source-entry work. The review does
not establish complete feature or actual-source assurance.

Run `20261130T225405-3fc223bb332c` passes the watch collector/corollary and
delivery-side array-declaration targets: 320 modules, 32,452 audited declarations,
28.637 runner seconds, and input digest
`5c09543452f1618f9807916293f90cf22692881938205d0ab87e0216978207d4`.
It is a warm Linux build and fresh axiom audit on CPU 4. This reconciles the
seven older dependency modules in the initializer worker's successful
`20261130T224233-6e82a6a3f985` snapshot, whose implementation is integrated at
`ba05cfb52e`. The source row derives component kind, original declaration bounds,
singleton choice extent, physical freshness and exact abstract component
values. Physical installation and the complete ordered-entry traversal remain
separate pending joins.

The [22:55 index](resumed-2255-run-index.json) retains 146 terminal attempts in
the same cumulative resumed window: 57 successes, 88 failures and one
interruption. It includes failed small proof repairs and experimental package
probes with their actual scope, not as complete-checkpoint results. Review
execution is retained separately in `external-read-locality-review/`. The
native containing-unit run and full Output_Profile certificate remain active;
their results are not included in the terminal totals. After the successful
lead check, CPU 4 was assigned to the initializer worker, leaving source work
on 6–7, package work on 5 and native verification on 0–3.

## Reached readers, initializer stores and recursive obligations — through 23:22 UTC

The [23:22 cumulative index](resumed-2322-run-index.json) records 184 terminal
attempts in the same resumed window: 72 successes, 111 failures and one
interruption. These remain mostly small focused elaboration attempts and
experimental diagnostics, not integrated assurance checkpoints.

Original array-declaration execution and successor metadata (`79f67f1a75`)
pass delivery reconciliation `20261130T230407-11df5a1140f3`: 311 modules,
32,127 declarations, 30.549 runner seconds. String/Character source headers,
actual object bounds, installed values and successor metadata integrate at
`92b1abe27b`. Fixed source-depth mixed readers, a unique typed assignment RHS,
checked store updates and arbitrary-watch actual-list effects integrate through
`69bf78aba7`, backed by the worker runs retained in the index. The assignment's
original source consumer and complete program endpoints are still in progress.

Stable delivery run `20261130T231957-3a311a67afe3` passes six targets:
`ScalarCallResultObligations`, `ScalarInitializerSourceTextStores`, and the
package `Tables`, `Locality`, `Conditions` and `Readers` targets. It audits 547
modules and 44,370 declarations with the unchanged three foundations. Its
22.846 runner seconds include a 6.886-second warm build and 4.253-second fresh
axiom audit, on CPU 4. The captured input digest is
`09673440471480a00bda0d955ab35975c95ecf063c6cbd3a894e60bd459eed85`.
The recursive collector and its [design](design/normalized-expression-obligations.md)
are committed at `a763ef40bd` and `e6494d6bb8`. They retain nested-actual
boundaries, reached Boolean flows, original actual schemas and the function's
declared return conversion. They do not replace source/program coverage or the
explicit physical solver-completion premise.

The package repair at `ba64fa4c58` establishes the total shared-library locality
bridge, equality with fitting original invocations, unchanged earlier callers,
immutable-seed locality and native/library ordinal alignment. Its concrete
scalar-only reached grammar is in `73832f8146`. The six-target delivery audit
reconciles the worker dependency differences. Original specification/private
entry construction and final native-reader connections remain open.

The earlier delivery reconciliation `20261130T230932-6ff4795da0e3` built all
524 Lake jobs but failed the runner's input-stability check before its axiom
audit: the lead added proof modules during the run. It remains failed. The
stable rerun reused those completed objects; nothing was waived. Two collector
attempts then failed at the named-array branch of a proof because Lean needed
an explicit conversion to the inherited actual checker before case splitting.
The fix changes no collector, theorem statement or admitted domain.

At this checkpoint the native containing-unit focus still runs on CPUs 0–3;
the isolated authoritative Output_Profile certificate on CPU 6 has completed
three of eight large chunks. Initializer work uses CPU 4, package work CPU 5
and reader work CPU 7, with coordinated short lead loans. Inspected live
threads remain within these sets. Native source inputs are unchanged.
Complete native/Lean assurance, the final source/producer/endpoint joins,
applicable full regression inventory, Rosetta closure and independent delivery
review remain pending. Proof-worker selection remains GPT-6.2 Astra Max;
live lead settings and whole-team usage are unavailable.


## Assignment bodies, ordered objects and the Main producer task — through 23:45 UTC

The [updated focused index](resumed-2345-run-index.json) adds the later terminal
attempts and includes the #469 assignment runs. Its cumulative 211 attempts
(85 successes, 125 failures and one interruption) are focused development
attempts, predominantly small elaboration checks, not integrated checkpoints.
Earlier archived bytes and failed outcomes remain unchanged.

The following checked worker commits have been reviewed and integrated:

| Scope | Worker commit → delivery commit | Successful managed check |
| --- | --- | --- |
| Typed Integer/Boolean assignment bodies and 528-token source fragment | `f0fc65af16` → `427a739292` | `20261130T232319-78097f85cf76`, 352 modules / 34,508 declarations |
| Nested RHS and destination conversion obligations | `fe8e34a7b7` → `64a8d27549` | `20261130T232622-8e2f5870b6e7`, 486 / 41,166 |
| Existing actual evaluation/schema preservation and original assignment reading | `9077c842f8`, `4e14958bab` → `e9d28265d1`, `c73fd6fd90` | `20261130T233255-965256a5f346`, 490 / 41,411 |
| Ordered object source traversal and runtime stores | `29966cd2d8` → `60f607e832` | `20261130T232524-0d974f83d8ad`, 322 / 32,489 |
| Empty object frames and actual argument declaration prefix | `def9848563` → `2f81f4345b` | `20261130T232929-356518ec7f93`, 323 / 32,494 |
| Matched package expression-completion reader | `8e8bb55bd1` → `24d8e987d1` | `20261130T233918-2254203699a4`, 654 / 64,026 |
| Original positional/named argument ordering | `083a20a912` → `bb80ee04e9` | `20261130T233758-83926c3cfc37`, 487 / 41,181 |

The delivery's own `20261130T232435-1d95b3fb5ff2` audit checks the source result
obligation collector and stored-object dispatcher together: 514 modules /
43,545 declarations, with the existing allowed foundations. The original
assignment source fragment does not replace the full Output_Profile certificate.
The matched package reader now derives its original frame and uses the original
completion to select body, closing cursor, result checks and read mask. Its
specification/private-prefix and final program joins remain pending.

The [admitted Main producer packet](package-main-producer/README.md), committed
as `46f1c818cc`, retains the concrete division task following a package
expression-function call. Run `20261130T233042-f290d042986c` passes five producer
checks in 6.082 seconds; all 12 native tool executable digests match the delivery
installation. The abstract function result and declared interval are present
in the submitted task, without a package body equality. The earlier successful
raw nonmember probe is retained separately and is not Silver validation.

At this checkpoint Linux detects eight CPUs. Live proof-process descendants
and threads are constrained to their allocations: native 0–3, initializer 4,
package/root focused rotation 5, full reader certificate 6, and reader/statement
integration 7. The native containing-unit run and full reader certificate remain
active. Complete compiler/Lean assurance, final endpoint integration, applicable
full regression coverage and final Rosetta/review reconciliation remain open.

## Invocation frames and original call wrappers — 2026-12-01 through 00:45 UTC

The [next focused index](resumed-0045-run-index.json) covers 80 attempts that
finished after the previous cutoff and by 00:45 UTC: 24 successes, 55 failures
and one interrupted trial. These are development checks, chiefly small Lean
elaboration attempts. They are not 80 complete assurance runs. Retained logs
and input inventories preserve the unsuccessful attempts and their outcomes.

| Integrated scope | Delivery commit | Successful managed evidence |
| --- | --- | --- |
| Raw initializer/header checks and argument entry | `aa7415b431` | `20261201T000200-26e3a099bd2c`: 451 modules / 38,853 declarations |
| Expression result/native input equivalence | `8b39888970` | `20261201T000334-5b3e1fd37b7a`: 687 / 65,133 |
| Original null/scalar assignment execution and shared-state locality | `d4c3a43ca0`, `d6003dc40e` | `20261201T000535-1fc595aa7436`: 500 / 44,842; `20261201T001235-8029373ea7a4`: 505 / 45,030 |
| Initializer Length_At comparison and closed parameter frames | `4f4d0ac061`, `6e8a110f57` | `20261201T001006-a7e40ec912ad`: 312 / 32,175; `20261201T002547-de14d435a5fe`: 594 / 49,226 |
| Native argument delimiter/selection/effects and complete input loop | `bc347bf512`, `48b3b30a45`, `e0c7e10489` | `20261201T001456-50310f942f68`: 290 / 31,012; `20261201T001916-44b41a4190f6`: 502 / 42,156; `20261201T003518-8fc8086d108e`: 504 / 42,401 |
| Expression_Body and interleaved package routine prefix | `73c56db71c` | `20261201T002348-a9c3b63a23f7`: 831 / 72,004 |
| Procedure body/declaration wrappers and unchanged header | `a75660411e` | `20261201T003101-73a48a379b31`: 433 / 42,987 |
| Concrete original initializer readers and output installation | `3eb2cf1605`, `a190f9e220` | `20261201T004026-cb419baace93`: 605 / 49,677 |
| Original Read_User_Call and complete watch-independent result projection | `67dd2cdc3e` | `20261201T003830-58800edc4cf3`: 505 / 42,457 |

Module/declaration counts describe each audit's import closure and must not be
added together. The worker successes precede delivery integration; their
captured inputs remain the basis of those claims. The output-installation
result imports the lead's then-uncommitted OutputPrefixExecution module, whose
bytes are captured in the worker inventory. The lead's combined reconciliation
is still pending at this cutoff.

The reached initializer grammar now derives each operand's source facts from
its actual declaration state, mask and interval-valued cells. Output RHSs use
one fixed pre-output invocation frame; the resulting vector is installed in
formal order before the ordinary body. Original call wrappers preserve both
the value/cursor and the full read effects, including rejected paths. These
joins do not yet establish the final program guarantee.

The lead's routine batch first failed on namespace/record and Option-bind
reductions; fixes preserve its statements and domains. A separate bounded
435-token Procedure_Prefix diagnostic then grew to about 18 GiB RSS in roughly
two minutes. The lead interrupted that local batch and split the renderer's
lexical reductions at token boundaries, retaining kernel checks for every
piece. The full source-certificate and native jobs were not interrupted.
Fragments remain diagnostic candidates until connected to the authoritative
whole-file extraction.

At 00:45 UTC, native containing-unit run `20261130T211729-e7b57117a8fc`
remains active on CPUs 0–3. Source run `20261130T220828-162aa2141b1b`
has passed all eight OutputBodyLines chunks and is building the aggregate
certificate on CPU 6. Initializer, delivery/package and statement workers use
CPUs 4, 5 and 7 respectively. The host detects eight CPUs; inspected live
threads remain inside 0–7. Selected proof-worker settings remain GPT-6.2 Astra
Max; live lead settings are not exposed.

The explicit remaining source/model work includes output and text statements,
array writes, procedure-call transfers, branch and loop composition, ordinary
declaration carriers, interleaved Main/package declarations and both final
program endpoints. Legacy call-free source assertions must be replaced or
reconnected to the actual new readers. Complete native/Lean assurance,
applicable regression coverage, final Rosetta records and independent delivery
review follow that integration. The draft feature is not merge-ready.

### Routine reconciliation at 00:48 UTC

Delivery run `20261201T004815-b72d672933a0` passes the combined routine,
initializer output/Main-entry and bounded native-fragment targets: 636 modules,
54,637 declarations, with the usual three foundations. Its build took 9.057 s
using the preceding focused builds; its fresh audit took 5.885 s. It is a warm
focused reconciliation, not a clean or complete Lean checkpoint. The
[00:50 index](resumed-0050-run-index.json) includes this result and its failed
predecessors. Root proof commit `14b80b5984` retains the six production modules;
`d06f3a7f98` integrates the Main runtime entry.

The split Procedure_Prefix and Function_Body_At fragment checks compiled in
33 s and 60 s in the preceding failed batch. That batch still failed because
the ordinary-function execution theorem needed an explicit Option-bind
reduction. The successful reconciliation reused those fragment objects and
rechecked the repaired theorem. These are checks against extracted original
fragments, with exact full-file binding still required. No native source or
admission domain changed in this repair.

The original group-scanner semantics and Main type-declaration preservation
integrate as `1a8da2a085` and `c8b3500104`, backed by worker checks
`20261201T004721-67b2ad7ac8a5` (115 modules / 12,310 declarations) and
`20261201T004855-b8c9b7e46732` (593 / 49,293). The latter preserves object
stores while extending subtype/named-array metadata and collecting both bound
checks. The full source-certificate run has now completed its aggregate
certificate and continues with the final helper target and fresh audit.

### Authoritative reader source and routine joins — December 1, through 01:21 UTC

The [01:21 index](resumed-0121-run-index.json) retains 56 completed managed
attempts in this interval: 18 successes, 37 failures and one interruption.
Failures remain failures; most are short focused elaboration attempts. The
index uses terminal time, so it includes the long source check that began the
previous evening. These are partial checks with incremental object reuse,
not a complete native or Lean checkpoint.

`20261130T220828-162aa2141b1b` finished at 00:55:10 UTC. All eight relocated
OutputBodyLines certificate chunks, their aggregate and the eight-helper
`Silver.ScalarOutputReaderSourceChecks` target passed, followed by a fresh
audit of 270 modules and 108,062 declarations. The runner took 10,000.909 s;
the build took 9,970.084 s and the audit 7.267 s. Its source target is
`bbc7d6ee335b456483f063e75cb9d1366efb9f8e`, integrated as `3fba28ed68`.
The original Ada file has SHA256
`ec82bcd6863ef0b9c7d4e69635520d0415266f7149b0a6e02cc9b6f73962515a`.
This establishes the named eight helpers, not every consumer or endpoint.

The successor consumer-source check `20261201T005643-737c70f4123c` reuses this
same physical proof workspace after its source snapshot advanced to
`7268d9fe1d`. The retained [cache-transfer record](source-reuse/462-consumer-source-seed.json.gz)
names the original successful run, source/object hashes and build times,
unchanged Ada/generator/tools, and the destination fingerprint. Its
uncompressed SHA256 is
`bd5b56060f7f41a76d727e098d4010c3ff754ca7a07cb1c3e48e54f753c8aa70`.
That successor is still running at this cutoff.

The ordinary local function/procedure checks now include actual invocation
frames, unused-definition obligations, closed-body effect preservation and
the exact native wrapper's body/return/closing-name observations. The
function/purity reconciliation `20261201T011309-85fcc98c307d` passes 642
audited modules and 56,661 declarations at `75aa79755d`. The earlier handoff
count of 645 was Lake's build-job count, not the audit's module count.
The array-write operand result at `968a5c67e7`, run
`20261201T011902-05a237090b88`, passes 503 audited modules and 42,094
declarations; its commit message's 504 likewise counts Lake jobs. It checks
both original operands and the explicit index obligation; its native source
join and statement constructor remain in progress.

Package completion/catalogue source fragments, success-to-prefix steps and
the complete declared completion postcondition pass focused checks through
`778c93baf9`. Main's interleaved object/type/routine walk integrates as
`40a91c705f`, backed by `20261201T011908-de359c48186c` (659 modules,
57,353 declarations). Its conclusion runs the actual object declarations
and preserves the exact callable prefixes while collecting all source-order
checks. Constructing that walk from positive raw native helper results
remains necessary at the program endpoints.

Native containing-unit run `20261130T211729-e7b57117a8fc` remains active.
The host detects eight CPUs; thread affinity checks keep that process tree
on 0–3, the initializer stream on 4, package/root focused checks serially on
5, the authoritative source check on 6, and reader/root focused checks
serially on 7. No process outside this allocation was launched for a proof.
Mixed output/text, array writes, procedure calls, control-flow source joins,
ordinary package callable construction, both final endpoints, complete
assurance, final regression/Rosetta coverage and delivery review remain open.

### Original array operands and routine headers — December 1, 01:38 UTC

The [01:38 index](resumed-0138-run-index.json) retains the next 22 completed
focused attempts: six successes and sixteen failures. They use the existing
warm workspaces. Failed elaboration attempts remain failed, including the
array-domain projection, implicit incoming-flow argument and new statement
imports; none establishes a complete capability checkpoint.

Delivery `3a4f79fe6b` is covered by `20261201T013351-5a640df488ee`, with a fresh
audit of 45,847 declarations. Original array target membership supplies storage
mutability and declared component ranges; both original operands produce their
checks and the explicit array-index obligation. The output payload covers exact
text evaluation, valid emitted effects and read locality. Connecting those
payloads to the native statement scanner remains in progress.

The sixteen routine-header/formal and parameter-frame helper contracts integrate
as `cc6ccab748`, from worker `cb7d269fc5`. Focused worker run
`20261201T013013-0fc3734217cb` passes 517 audited modules and 46,146 declarations.
The retained physical fragment checks 4,938 tokens; whole-file instantiation
remains part of the source checkpoint. Worker `f3eb31535d`, delivered as
`d9e7307b01`, recovers Main's selected object/type step and the entire installed
expression-function state. Run `20261201T013512-f15d562d08a2` passes 661 audited
modules and 57,367 declarations. These are focused, freshly audited results.

The continuing native containing-unit run remains on guest CPUs 0–3 and the
authoritative consumer-source run on CPU 6. The three remaining proof streams
share CPUs 4, 5 and 7, with the lead and initializer worker explicitly handing
CPU 4 between checks. The restarted host reports eight CPUs, allowed mask 0–7;
the inspected proof threads retain their assigned masks. No running native
proof or authoritative source checkpoint was restarted for these changes.

At the next [01:44 cutoff](resumed-0144-run-index.json), eleven further attempts
are retained, with four successes and seven failed focused elaborations.
`20261201T013956-8e69aa3d3747` passes the array statement execution and locality
targets: 521 audited modules, 45,736 declarations, 28.062 managed seconds.
Delivery `30315a06a8` connects the original operands to the concrete selected
component, preserves declared ranges and incoming flow, and bounds shared
writes by the finite list of the array's components. Source success-to-reading
construction is still being integrated separately.

The Integer and Boolean assignment bodies and both Boolean component helpers
integrate as `725393c6c3` from worker `c6a2586ed6`. The physical fragment run
`20261201T013618-9aadb7f36378` audits 514 modules and 46,015 declarations; its
1,917 tokens were independently lexed in the kernel from 10,759 original
source bytes. `f1609b23fc`, from worker `bcd3da8e36`, connects a selected output
arm to its checked payload and exact successor scan. Worker run
`20261201T014055-9979112461e4` audits 508 modules and 45,231 declarations.
The lower physical text-scanner-to-grammar join and the central output
execution constructor remain in progress at this cutoff.

### Array successors, valid output effects and declaration inputs — December 1, 02:00 UTC

The [02:00 index](resumed-0200-run-index.json) retains 22 further completed
focused attempts: six successes and sixteen failures. These use the existing
warm Linux workspaces; none is complete feature validation. The failed attempts
include local elaboration, source-token reduction and renderer repairs. Their
original outcomes remain intact.

Delivery `621a09ae92` adds checked output execution and preserves validity of
the complete observable-effect list. Run `20261201T014542-76dce733c773` audits
525 modules and 46,093 declarations. The original native array bodies now
produce both operand readings and the exact statement successor, integrated as
`bf89977ae9` and `fba5cbad14`. Worker runs
`20261201T014721-2be7e52838e2` and `20261201T014908-53bc6bf5b748` pass their
focused reading and dispatcher targets. The latter used the previous central
statement dependency; the array constructor is unchanged, and the integrated
dependency check remains pending at this cutoff.

Initializer commits `13b40e05eb`, `28eac5ce69` and `def89e36f5` integrate worker
`749790d6b7`, `69a0d1ef82` and `891297c23d`. The corrected Integer/Boolean
declaration wrappers take the actual interval-valued component pool rather than
the legacy `List Int` snapshot. Run `20261201T015031-3fc18a71ae67` passes 672
modules and 58,148 declarations, including Main invocation, output bindings and
original declaration-header/body fragment checks. Full array-state transport
through Main remains in progress.

The first expression-input procedure payload passes run
`20261201T015513-80f37f76e9fb`, auditing 499 modules and 41,855 declarations.
It establishes nested input checks, evaluation in one incoming state and
callee result domains. The subsequent explicit `in out` input and local/package
copyback extension is a new draft at this cutoff, not covered by that success.
Native association, alias and dispatcher joins also remain open.

The native containing-unit proof and authoritative consumer-source check
continue on CPUs 0–3 and 6. Worker checks use CPUs 4, 5 and 7, with explicit
handoff of CPU 4 between the lead and initializer stream. The host reports
eight CPUs and active proof-thread affinity remains within those allocations.

### Complete consumer source and procedure composition — December 1, 02:15 UTC

The [02:15 index](resumed-0215-run-index.json) retains 23 completed attempts:
eleven successes and twelve failures. It includes the authoritative consumer
checkpoint `20261201T005643-737c70f4123c`, which completed at 02:11:24 UTC with
767 audited modules and 155,544 declarations. Its build took 4,452.673 seconds,
the fresh audit 9.826 seconds and the managed run 4,476.240 seconds. It used
one worker and one Lean thread on guest CPU 6, retaining the earlier documented
source-certificate workspace. This is the complete selected consumer-source
closure, not the complete feature or whole-project checkpoint.

The nineteen checked consumer theorems integrate as `2b30f5a308` from worker
`a7d53b6095`. The compressed
[completion comparison](source-transfer/462-consumer-source-completion.json.gz)
and [workspace seed record](source-transfer/462-consumer-source-seed.json.gz)
retain their binding inputs and object hashes. At `2b30f5a308` all 747 versioned
audited modules match; the other twenty modules are generated certificates.
All 141 authoritative Ada inputs, ten script inputs, the generator and tools
match. At later `041d14eabf`, two audited modules changed to preserve the exact
rejection flag: `ScalarCallBooleanOperands` and `ScalarCallTextComparisons`.
The successful older closure remains evidence for its recorded bytes; the
affected closure must be checked on the final combined inputs.

`997f2e7a83` adds mixed expression and explicit in-out inputs, complete
conversion schemas, and local/package procedure execution with checked
copyback. Run `20261201T020048-96486785cd16` passes 528 modules / 46,196
declarations. `369a5333bc` adds input and copyback locality from earlier
callables' proved footprints; run `20261201T020505-13e83befaaae` passes 529 /
46,208. These results preserve arbitrary caller input/rejection flags, current
String values and observable effects. Native association and visible-state
reset correspondence are still being connected to these payload theorems.

Original procedure selection and physical formals integrate as `2358b0a2a2`.
The unified original actual traversal, alias guards and early semicolon return
integrate as `0345107a2c`; run `20261201T021013-4c91cc94ef92` passes 517 /
45,806. Its new source predicates still require their fragment and authoritative
instantiations. Control and text trace modules integrate as `dffaefb722`,
`f1c53f10cd` and `041d14eabf`; their focused audits do not yet construct every
native text leaf or a complete control walk. The earlier integrated Main entry,
formal selection and guard batch `20261201T020848-6ac3fa61a547` passes 672 /
58,065 on its captured inputs.

Initializer worker `042e44b2e5` passes run `20261201T021424-43a881544d9d`, with
663 modules and 57,898 declarations. It checks Character/String guards and
actual declaration fragments, physical aggregate installation, and the complete
Boolean reader record. Integration and final reached-cursor transport are
pending at this cutoff.

After the consumer run finished, CPU 6 was reassigned to the lead's focused
composition checks. Initializer work now owns CPU 4 continuously, procedure
source work CPU 5, text/control source work CPU 7, and the continuing native
containing-unit proof retains CPUs 0–3. No native source or productive run was
restarted. Complete native and Lean assurance, all remaining source/statement
joins and both final program endpoints remain open.

### Loop state and original procedure successors — December 1, 02:36 UTC

The [02:36 index](resumed-0236-run-index.json) retains 42 completed focused
attempts since 02:15: thirteen successes and twenty-nine failures. These are
incremental warm-workspace checks. Failed elaborations and the input-stability
failure remain failed; they do not count as successful assurance.

`b0dd84fc06` adds the finite loop execution contract over arbitrary input and
rejection flags, persistent package/local writes, fixed String shapes and the
entire accumulated effect trace. `f079f226a1` adds actual readonly-target
preservation for the existing basic statements, recursive conditional
progress, counted-loop empty/definite/uncertain exit flow, and nonempty
constant-array iteration. The stable combined checkpoint
`20261201T023447-827e77899e51` passes 571 modules / 47,836 declarations, with
only `propext`, `Classical.choice` and `Quot.sound`. It also checks the
integrated native procedure successor closure. These loop contracts still
require construction from native loop headers and bodies; no full-source
program endpoint is claimed.

The previous loop/progress attempt built and audited successfully but remained
failed because the lead added the next proof module before its final inventory
comparison. The stable combined checkpoint froze the complete inventory, reused
the matching successful objects, rebuilt the changed conditional induction,
and performed a fresh audit. This is the actual manual incremental-reuse basis.

Worker procedure commits `826ff375fb`, `e9013c70af` and `2ce5eddca9` integrate
as `e2b49b2e50`, `417477d255` and `2db78f43cb`. They derive formal-order output
updates, physical write-bit membership and local/Main/package successor flow
from the original calls and source layouts. Semantic sibling/hidden alias
checks and central statement/declaration-prefix integration remain open.

Initializer worker `1f8531bbd8`, integrated as `001fc8286c`, passes
`20261201T022752-f091d7dc47a3` with 680 modules / 58,357 declarations. It
derives all five native object-helper choices from their reached operands and
proves that static-bound observations agree across physical array stores.
It does not assume equality of whole readers whose dynamic array values can
differ. Reached Main store transport remains in progress.

Text workers `7e13719ba4` and `951520769e` integrate as `523300d875` and
`6ea3dad2cb`. Their original String-name/literal and Image checks pass
`20261201T022706-8beb65b1eb83` (46,480 declarations) and
`20261201T023131-7c8eea6a5175` (46,524 declarations). Scanner decomposition,
remaining text mutations and the native control walk remain incomplete.

The native containing-unit proof `20261130T211729-e7b57117a8fc` is still
active on unchanged Ada. A live thread-affinity check confirmed all its
processes and solver descendants stay on CPUs 0–3; the active initializer
Lean process and its threads stay on CPU 4. The other worker allocations
remain CPU 5 and CPU 7, with lead checks on CPU 6. The host reports eight
allowed CPUs. Complete native/Lean assurance, final regression/Rosetta
closure and independent implementation review remain outstanding.

### Rejection and recursive procedure composition — December 1, 03:05 UTC

The [03:05 index](resumed-0305-run-index.json) retains 63 completed focused
attempts since the previous cutoff: 22 successes and 41 failures. These are
warm incremental builds followed by fresh audits. Failed attempts, including
elaboration repairs and an input-inventory change, retain their failed status.
They are not complete feature assurance.

`834e478e22` connects the inherited Reject statement to original selection,
semicolon progress, path transfer and the observable rejection trace. Closed
routine effect preservation now uses both the original purity flag and the
no-arguments fact derived through the actual header/declaration/parameter walk.
Purity alone does not exclude Reject. Run `20261201T025508-a84b38d5c514`
passes 650 modules / 56,775 declarations across the statement, locality,
function and procedure targets.

Original procedure signatures, formal ordering, semantic alias separation and
final native effect masks integrate through `f9e42d20a6`. The worker's
`20261201T025259-584ad6a9414d` passes 617 modules / 50,355 declarations.
`af6003e64f` and `f275d3e0e5` connect that original reading to checked execution,
all copyback conversions, package-state reset and preservation of readonly
binders. Their focused audits pass 50,431 and 50,438 declarations respectively.
The recursive body in `df9aad6127` uses one caller layout for checking and
execution, and composes those procedure statements with guards and both loop
forms. Run `20261201T030302-bca98054b667` passes 632 modules / 51,138
declarations. Runtime signatures/effects must still be joined to the original
declaration prefix when constructing the complete body from native success.

The physical Main declaration/array batch integrates as `86c951ffa4`, with
worker run `20261201T025059-8de89f1a0e13` passing 688 modules / 58,525
declarations. Original Put/Put_Line recovery and Character indexing/grouping
integrate through `2ac80219bc`; the latter's 799-token native fragment and
semantic reading pass `20261201T025808-e2e4bf0a1d4e` (534 modules / 46,691
declarations). `9127b3fc50` integrates loop execution locality; its worker
check passes 311 modules / 32,178 declarations. Each result applies to its
captured inputs. Subsequent shared-definition changes need reconciliation at
the stable delivery checkpoint.

Native run `20261130T211729-e7b57117a8fc` continues on the frozen output-profile
source. At this cutoff it has advanced to the Boolean relation helper. A live
check found all 80 threads across its 79 processes restricted to guest CPUs
0–3, with no exception. Initializer, procedure/locality, lead and text/source
checks retain CPUs 4, 5, 6 and 7 respectively. The host reports eight CPUs.
Complete source walks and ordinary/package routine construction, remaining
text mutations and initializer reader joins, final program endpoints, complete
native/Lean validation, regression/Rosetta closure and independent final review
remain open. No merge or supported-feature claim is made.

### Original statement and package initializer joins — December 1, 03:45 UTC

The [03:45 index](resumed-0345-run-index.json) retains 64 completed focused
attempts since 03:05: 25 successes and 39 failures. Builds are incremental in
warm workspaces; successful managed runs include fresh axiom audits. All failed
attempts retain their failed status, including a run that built the package-object
source fragment but then failed in a separate local-loop target. This checkpoint
is partial validation, not complete feature assurance.

The text assignment constructor now participates in original statement reading,
checked runtime execution, recursive scope, package effects and relational
locality. Worker `8b8c10d47f` integrates as `494a86d5c6`; its six-target caller
check `20261201T033037-58425f57f850` passes 730 modules / 60,210 declarations.
Original Integer and Boolean assignment reconstruction integrates as `5ff8483b52`
from `3ee446fbbd`; `20261201T034157-e0b57be625b4` passes 548 modules / 47,632
declarations. All three loop headers, binder capacity, copied entry and
empty/definite/possible exit flows integrate as `482247e9c6`; worker run
`20261201T034104-bd0d74a5f4cc` passes 540 modules / 47,491 declarations.

Stored initializer facts now retain static/refinable fields and distinguish
the declared-name context mask from the native Ordinary_Input mask. The latter
is empty for Boolean/Boolean-array and text subreaders; Integer_Initializer
passes its explicit mask. `d61e920d3f`, `5726b9e0ee` and `1ce92d3ee2` integrate as
`0ba3b1b3d8`, `6205946b09` and `47bf1c9e97`. The final five-target worker check
`20261201T033604-8f52c04c6a06` passes 753 modules / 61,078 declarations, including
three original source-fragment targets. Package-frame mapping uses the shared
reader-transport lemmas, not the Main-only local-slot correspondence premise.

The package invocation/library adapter in `d385c74656` passes
`20261201T032121-c525f65256c2` (881 modules / 74,719 declarations); ordered
initializer locality in `7f615c36b1` passes `20261201T032345-f15ae2f59d16`
(302 modules / 31,798 declarations). These adapters still require construction
of their body, layout and initializer contracts from original completion.
`6e116c9e04` gives the changed Package_Object_At its own staged interpreter and
source rendering and recovers the actual ordinary local-declaration walk.
Run `20261201T034320-59a17eb52fb3` passes 707 modules / 69,050 declarations.
The 1,125-token extracted object fragment built in
`20261201T033752-e8200ae90d9b`; that overall run remains failed. The final
whole-file certified token binding is still required.

Native containing-unit run `20261130T211729-e7b57117a8fc` remains active on
unchanged output-profile bytes. The [subsequent live affinity observation](affinity-0347.json)
records the observed processes/threads, no CPU exception and the unchanged
source SHA-256. The allocation remains native 0–3, initializer 4, control source
5, lead 6 and text/application-tail 7, within the host's eight-CPU allocation.
Physical statement/control traversal, Main/closed/package initializer and
callable-prefix construction, final program endpoints, complete native/Lean
assurance, regression/Rosetta closure and independent final review remain open.

## Package initializer observations — December 1, 04:27 UTC

The [run index](resumed-0427-run-index.json) retains the 75 terminal focused
attempts after 03:45 through 04:27 UTC: 27 successes, 47 failures and one
interruption. This is a warm incremental checkpoint with fresh successful axiom
audits, not complete feature assurance. Failed attempts retain their outcomes.
The existing artifact manifest records each compressed source event/log and
evidence file; every newly compressed file was decompressed and checked against
its original bytes.

`4acbbc657f` connects package initializer readers to the stored source-identity
layout and completed callable prefix. Run `20261201T041119-5f9eec77c12f`
passes 78,340 audited declarations. The native callback binding at
`177be056df` passes `20261201T042541-76a2567e1355`: 876 modules and 78,496
declarations. All 2,163 captured input hashes match that committed source.
The Integer call retains its explicit self mask; the Boolean call retains the
context mask but supplies the original empty input mask. The array-free package
frame is proved independent of the physical array pool, while the pool remains
an explicit callback input.

`082115fd24` proves the physical header/semicolon bounds and the native
Integer/Boolean installation steps' preservation of stored reader facts.
`20261201T042129-3bcf5f455d4d` passes 874 modules / 78,390 declarations.
`d2ed3fca38` then recovers formed and admitted original declaration rows from
successful native branches, with the next stored facts. Its run
`20261201T042257-7a61fb46a825` passes 880 modules / 78,512 declarations;
all 2,162 captured inputs match. These lemmas still require the enclosing
physical declaration traversal and caller invariants to be constructed.

The text-initializer correspondence repair at `7cfd2e0c4e` preserves every
native declaration guard and compares installed fields only after acceptance.
A failed native Character close can retain unused fields while returning a
zero cursor; it must not be equated with a fully cleared rejected operand.
Both sides still produce the same rejected declaration state.
`20261201T041139-c4c2f87b9064` passes 756 modules / 61,014 declarations.
The recursive Character success-field proof at `a0926d5c80` passes
`20261201T041813-866db6c6916a` (763 / 61,771), and String trace/budget
reconstruction at `1a3bcff0c5` passes `20261201T041927-85775c4ee3c8`
(254 / 27,802). Their remaining semantic/source joins are not yet claimed.

Ordinary control leaves, guard domains and loop blocks at `1e12b65e58` pass
`20261201T041707-cd02c42449f5` (683 / 55,826). The original application-tail
and package effect transport are integrated at `da378791c8` and `2ac8731a2f`;
their retained runs are `20261201T040713-4e816da61b48` and
`20261201T040825-838affd05cba`. Original ordinary source selectors are integrated
at `651188b9e0`, with run `20261201T041159-18f94e248ee6` (507 / 47,699).

Native containing-unit run `20261130T211729-e7b57117a8fc` is still active on
frozen Ada. At 04:26:39 its active entity is `Alternative_Body`, after the
earlier `Loop_Body` process exited. This is progress, not a terminal proof
result or a count of remaining obligations. Live affinity inspection found
no proof/solver thread outside guest CPUs 0–7; Linux detects eight CPUs.
Allocation remains native 0–3 and focused workers 4, 5, 6 and 7. No complete
checkpoint or supported-feature/merge-ready claim is made.

## Physical text readers and package entry — December 1, 04:50 UTC

The [run index](resumed-0450-run-index.json) retains 56 terminal attempts
after 04:27 through 04:50 UTC: 22 successes and 34 failures. New compressed
artifacts were compared with their source bytes when retained. These are warm
focused checks and fresh audits, not the complete assurance checkpoint.

`4cd97f6497` derives the stored hidden frame and the positive, nonempty
defining-name mask from successful package declaration parsing. Run
`20261201T043639-e52319f813dd` passes 873 modules / 78,410 declarations.
`c731cad517` establishes the source-byte freshness invariant from formal order
and preserves it through scalar local installation; its focused run
`20261201T044158-be1eb48c3fcc` passes 248 modules / 28,505 declarations.
The three owned proof files still match their captured input hashes.
`d21e9e402e` supplies native row ordering, hiding/append preservation and the
distinction between a captured state identity and a new local identity.

Combined delivery run `20261201T044602-73ee578ec886` passes 931 modules /
82,399 declarations for the package layout, complete original String reader,
Character installation and ordinary statement sequence. Its preceding failed
attempt retains two layout proof errors and a missing worker dependency,
`1cde1429c2`, subsequently integrated as `6c58d9b765`. The successful check
uses that dependency. It precedes the later Main-catalogue and ordinary
execution integrations, whose worker checks are recorded below.

`11740de8cb` integrates the full original String reader from worker
`9d6cb6015f`; its run `20261201T043940-fd30a6a4483e` passes 562 modules /
47,525 declarations. The complete Main object alternatives and callable
catalogue preservation integrate as `82de7d2a6c` and `f552843d30`.
Their worker checks are `20261201T044610-60fe9527be2a` (788 / 62,242) and
`20261201T044646-a13bce26f7ca` (790 / 62,282). Ordinary finite-depth reader
execution integrates as `c0a7609945`, checked by
`20261201T044524-56acd3812f91` (691 / 55,982). That theorem currently has
the local-frame restriction; package-routine dispatch still needs its own
physical reader and frame connection. These results do not establish final
Main/package execution endpoints or complete source correspondence.

An independent Astra Max inspection by the completed String worker identified
required package assembly work: specification constants must seed the entry
alongside formals; exact initializer read masks must reach the routine effect
summary; and non-local object callbacks need the changed no-call reader
specializations. These remain in the current #463/#444 delivery, without
reclassifying constants, assuming successful initialization or deferring source
correspondence. The existing source-derived specification seeds and their
concrete execution are the basis of the entry repair. The local freshness
lemma above covers formal-only facts and is not claimed as the complete
package-entry invariant. Failed effect-equality drafts remain failed.

At 04:49:21 UTC native run `20261130T211729-e7b57117a8fc` was checking
`Function_Locals_Model` after progressing through the body and parameter
helpers. All 62 inspected live threads were confined to CPUs 0–3. The frozen
Ada SHA-256 remains `ec82bcd6863ef0b9c7d4e69635520d0415266f7149b0a6e02cc9b6f73962515a`.
The two Main worker batches explicitly used CPUs 4 and 7 with two workers and
two threads, while root and control work used 6 and 5. After their completion,
the package seed worker took CPU 7 and Main returned to CPU 4. The shared
allocation remains eight; no native interruption or cache reset was needed.

## Seeded package entry and complete initializer branches — December 1, 05:18 UTC

The [run index](resumed-0518-run-index.json) retains 42 terminal focused
attempts after 04:50 through 05:18 UTC: 10 successes and 32 failures. Each new
compressed artifact was compared with its source bytes. Failed elaborations
remain failed, including the combined build that finished successfully but
whose evidence was rejected because the lead integrated other governed inputs
while it ran. The following successful integration used a frozen inventory.

`fe2ca017c8` integrates the original specification-seed entry from worker
`f7b60688ad`. It includes specification Integer/Boolean constants, hidden
constant flags and the complete formal domains on each invocation. It derives
the stored reader state, source-byte frontier and row order from the original
specification inventory and physical Routine_Frame. Its concrete execution
loads the same original seeds before the local declaration trace. Worker run
`20261201T050515-9978ef2359c6` passed 879 modules / 78,472 declarations.
This resolves the seed-entry omission noted above; the complete local walk is
still being connected.

`ec119afd50` and `6699410ac9` retain the complete physical Integer and Boolean
initializer results and tie their effects to the same original parsed operands.
`61493bca97` derives scalar-only locality of the complete reached grammar,
including nested actuals and Boolean chains, and covers the original row's
read footprint using the stored earlier-function summaries. Combined delivery
run `20261201T051001-17a35afd3edf` passed 933 modules / 82,493 declarations,
with a fresh axiom audit. The six inspected root/seed/rank source files still
match its captured inputs. That batch also includes ordinary source recursion
at `6f391356a2`, integrated from worker `9a00df148b`; the worker is still
connecting the rank guards to each legitimate original recursive call.

`ddfeb09f94` combines each complete physical Integer/Boolean branch with its
formed, admitted original row, stored successor and covered read effects.
The reader domain comes from the live Hide_Outer result and its actual
Valid_State guard. Run `20261201T051648-e677730372d6` passed 893 modules /
78,716 declarations; both owned files still match their captured hashes.
The semicolon/next-declaration sequence and authoritative package endpoint
remain current delivery work, not assumptions supplied by these checks.

The control worker's physical application conditionals and every advancing
ELSIF arm integrate at `b3cc894f69`, with run
`20261201T050158-5bf03a9a6cf3` (761 modules / 58,717 declarations).
`4b129795d8` retains global-identity agreement through copied loop frames,
checked by `20261201T045626-6af82edf1849` (755 / 57,884). The ordinary/application
block must also retain the actual earlier procedure table for each call;
that association is being added before the concrete callable binding is claimed.
Main expression-body checks are still building their worker import closure.

The no-call package-reader investigation found a raw Boolean mask discrepancy:
with the qualified stored Boolean P.X and a self mask P, the old helper can
return a cursor where the changed leaf rejects the qualifier. This is not yet
a reachable admitted package counterexample. The worker is proving the actual
source-derived nonlocal domain and binding the current callbacks; unrestricted
old/new reader equality is not claimed. This remains required #463 work.

At 05:18:22 UTC native run `20261130T211729-e7b57117a8fc` had reached
Procedure_Body_At, entity 74244. All 46 sampled threads in 45 descendant
processes were confined to CPUs 0–3. Its Ada source hash remains
`ec82bcd6863ef0b9c7d4e69635520d0415266f7149b0a6e02cc9b6f73962515a`.
The other lanes remain Main/closed CPU 4, control/source CPU 5, root package
assembly CPU 6, and package seed/no-call CPU 7. The worker sessions retain
GPT-6.2 Astra / Max selections; the lead's live model/effort was not independently
confirmed. All results above are focused Linux checks; complete assurance,
regression closure, Rosetta delivery and final review are still outstanding.

## Resumed contract repair and source construction — December 2 through 01:15 UTC

The owner requested resource-failure diagnosis, accepted repair of missing
contract facts before budget changes, and noted the host has room to consider
4 GB per solver. The [retained diagnosis](resources-20261202/README.md) records
the failed containing-unit run's actual 18 unresolved sites, first successful
whole-helper repairs and current affinity/memory samples. Six original sites
now pass at unchanged limits. Native signature/completion and loop-model checks
remain in progress in a separate writable workspace; their changed Ada bytes
have not yet been integrated into the feature branch.

The source-construction workers resumed their previously recorded Astra Max
roles. The ordinary function definition and return are constructed from native
declaration success at `ebd81ca860`, with worker run
`20261202T005124-dd42ea9026b1` (979 modules / 83,449 declarations). The ordinary
procedure's actual initialized outputs, selected body reader and earlier calls
integrate as `cad86dfdcc`, checked by `20261202T005531-ad302bdce2b9`
(982 / 83,481). `85a223be27` supplies the concrete reached Main function and
procedure callbacks, including the ordinary/expression-body choice; the
reached invariant is derived in the native declaration walk, while the old
reader API retains its default domain. Its worker check is
`20261202T005656-4e221358db5a` (986 / 83,493).

The original condition grammar now derives both physical branch ranges on
hidden package rows (`f5bdd5671b`), and each real guard visit recovers the
positive and negative reader frames (`cf238d400b`). The conditional accumulator,
optional else and all elsif arms compose at `8c6297bfbf`. Worker runs
`20261202T005610-22faae764ae2`, `20261202T005826-e6821a42d561` and
`20261202T010058-7fef07f4a0ab` respectively pass 768 / 58,913,
769 / 58,951 and 771 / 58,981 modules/declarations.

Delivery reconciliation `20261202T010315-cfb6df810156` passed the combined
`ScalarInitializerMainSourceReaders` and `ScalarControlApplicationConditional`
targets: **1,063 modules, 86,391 declarations**, with only `propext`,
`Classical.choice` and `Quot.sound`. It took 310.97 seconds on CPUs 6–7 with two
automatic Lake workers and two threads per Lean process, reusing the existing
delivery workspace. Its input digest is
`987f3d5b17b47c3959363276730ce655a64e4f702e8c687cae6729d04027e9ff`.
This is a focused check and fresh axiom audit, not a complete feature checkpoint.

After that stable-input run finished, `7caba66982`, `3f415c6019` and
`d0e2cbb098` integrate copied package loop layouts, finite-depth statement/tail
composition and their original ranked source endpoint. Their separate worker
checks are `20261202T010519-c7acaf88b10c` (774 / 59,054),
`20261202T010658-6d7e7d43e9e5` (774 / 59,009) and
`20261202T010838-1fc9832444d0` (775 / 59,076). The worker retains exact input
hashes; these later commits were not in the earlier delivery reconciliation.

The registry's older repeated `ScalarInitializerPackagePhysicalRows` failure
remains a failed historical run. Its repair already passed in the two-target
`20261201T051648-e677730372d6` run at `ddfeb09f94`, documented above; it is not
a new unresolved obligation. Fresh current failures and source snapshots remain
in the managed ledger. Final Main/package invocation joins, footprint-to-mask
coverage, native contract repair, complete native/Lean assurance, regression and
Rosetta closure, and independent delivery review remain outstanding.


## Continued contract repair and source joins — December 2, 02:10 UTC

The [resource record](resources-20261202/README.md) now retains successful
whole-helper checks covering seventeen of the original eighteen native failing
sites at the unchanged limits. `Read_Primary_Into` passed 113 checks in
`20261202T015532-4f7627fea615`; `Read_Chain_Into` and affected caller coverage
remain outstanding. Both unsuccessful intermediate repairs remain failed.
The record corrects the configured-timeout interpretation using the pinned
Why3/cache-wrapper source and live process limits: 60 is the policy timeout;
the observed CPU guard is 241 seconds, and memory is 1,000 MiB of address space.

`d6d91098cd` recovers both single-file Main forms and the packed declaration
entry from source scanning, with worker run `20261202T014036-d0ad6d5670f8`
(1,170 modules / 94,012 declarations). Delivery reconciliation
`20261202T014052-8ace67e9d53d` separately passed MainFromHeader, MainBodyEntry,
MainImported and ApplicationStatementEquation: 1,150 modules / 93,380
declarations. The managed duration was 222.03 seconds, with a 226.812-second
outer invocation. This reconciliation precedes the MainSingle/MainPackage
commit and does not validate those later modules.

Control commits `16a009342b`, `15bf140032` and `8c335a5dce` connect package
block footprints to the same source-decoded block and its returned native
read/write masks, including guards, loops, assignments and procedure actuals.
Worker run `20261202T015510-0e319bbc4240` passes 793 modules / 59,388
declarations. Its `ScalarExpressionFunctionSource` dependency predates the
already-integrated `localHeader_advances` factoring; the next delivery batch
must reconcile this dependency. `6d3f0bb76b` preserves every accepted or rejected
application scan when replacing function bodies with bodies having the same
declarations. Worker run `20261202T020329-351a097daf98` passes 783 modules /
59,306 declarations. These are focused Linux checks with fresh axiom audits,
not the complete capability checkpoint.

Main wrapper/body-entry connections and the ordinary package completion
callback remain active worker tasks. The root assembly still must derive the
completed mixed callable prefix from the actual specification/body fold and
join Main with the whole program obligations and actual-source endpoint.
Final native/Lean assurance, regression and Rosetta closure, and independent
review remain required. No feature completion or merge readiness is claimed.

## Recovered Main entry and package return joins — 2026-12-02

The package return/ending join (`22f6902eba`, integrated as `4e3ae49f5f`)
passed focused run `20261202T023502-4a9ef47d9348`: 1,141 modules and 89,022
declarations, with the three permitted foundations, in 37.517 managed seconds.
The frame premise now asks only for the scalar fields and preceding state slots
used by the proof: output formals are appended after locals and need not be
source-sorted. No admitted input domain was narrowed.

The Main wrapper join (`a5505a8ec4`, integrated as `aafeec4910`) passed
`20261202T023557-3b0305676ffd`: 1,177 modules and 94,278 declarations, with the
three permitted foundations, in 30.706 managed seconds. It recovers the actual
four-argument declaration call and catalogue-bearing body call from package Main
acceptance for arbitrary incoming local values. Whole-file source binding and
the enclosing specification/body construction remain outstanding. Both runs
used one managed worker and one Lean thread, on CPU 5 and CPU 4 respectively.
These are focused cached checks, not a complete delivery audit or kernel replay.

The daemon restart near 02:43 UTC preserved the running native queue, source
changes and proof caches. The final originally failing helper completed
successfully during recovery; the [resource record](resources-20261202/README.md)
records its exact scope. Agent sessions were restored with the existing isolated
worktrees and CPU allocation. No proof-policy limit changed.

The combined delivery check `20261202T024610-a806473cac8c` then passed all
six selected targets, auditing 95,129 declarations in the selected dependency
closure with only the three permitted foundations. It includes the empty
package-prefix invariant and preservation of unit/export metadata through
mixed routine histories, as well as the Main and control-flow joins above.
It used two workers and two threads per Lean process on CPUs 6–7; build and
audit phases took 111.035 s and 6.344 s. This remains partial validation.

## Original Main execution and package domains — December 2, 03:26 UTC

All eighteen original native failure sites and the affected caller queue passed
complete-helper checks at the unchanged policy; the final caller completed at
03:09 UTC. The [resource record](resources-20261202/README.md) records the
three callers, final source identity, 1,477 resource observations and the
remaining complete-native checkpoint. The failed containing-unit run remains
failed. No solver memory/timeout increase or application-policy change occurred.

The reviewed Main work now recovers one original statement block from either
physical body reader, discharges its checks, and executes it on the stores
constructed by the original declarations. The packed Main theorem also retains
the selected argument, invalid-input rejection, ending/EOF checks and actual
native call equations. Worker commits `734f5a8056`, `5d67ec3c84` and
`a3e3a8f0a8` integrate as `302170ddd9`, `334b8d0107` and `e4f64ad588`.
Their corresponding focused runs are `20261202T025950-0949b308a7bc`,
`20261202T031018-76ff5a4005fe` and `20261202T031619-1fe17e063fa0`.

Package output initialization now derives the original ordered RHS rows,
retained explicit/nested read masks, source terms, discharged checks and values
in the fitting preappend invocation frame. Worker `1036669f03` /
`20261202T031251-801b6b012721` and `7cc93ef0b3` /
`20261202T031544-bdada07ac073` integrate as `6faa6c56af` and `80c822c89b`.
The separate native effect-mask width proof, `d169d53d9a` /
`20261202T031809-81bba3dca139`, integrates as `bbe8073bea`; it does not assume
a safe semantic routine or completed interface proof.

The lead aligned the package expression callback with the canonical
`initializerLengths` grammar and proved its equality at the current header
from declaration agreement. The original unit/specification/object histories
now derive the initial callable prefix, original unit identity and native
representation domains. Existing specification inventory proofs were moved
unchanged to a smaller dependency module; source-specific imports remain in
their correspondence modules. This does not remove the outstanding requirement
to repair the obsolete scalar source bridge.

| Delivery focused run | Selected closure | Result |
| --- | --- | --- |
| `20261202T031424-5af4a4436807` | Package initial frame/invocation, output frame, Main statements | 94,080 declarations; build 9.837 s, audit 4.664 s |
| `20261202T031855-280ba8065b39` | Original object domains, output execution, packed Main execution | 1,269 modules / 95,866 declarations; build 14.111 s, audit 4.452 s |
| `20261202T032058-e382151b12a9` | Shared original specification inventory and metadata types | 55,584 declarations |
| `20261202T032441-47dd0a9eb122` | Specification-derived domains/inventory for the mixed unit history | 877 modules / 75,347 declarations; build 6.177 s, audit 4.311 s |

These cached focused checks performed fresh axiom audits with only `propext`,
`Classical.choice` and `Quot.sound`. They are not complete assurance or kernel
replay. Original failed attempts are retained alongside the successes. A
missed old reader definition and overexpansion of lexical helpers caused
deterministic Lean heartbeat failures; matching the actual definition and
using existing lexical equations fixed them without raising resource limits.
Other failures were ordinary elaboration errors. The broader legacy
`ScalarExpressionNativeEquations`/`ScalarExpressionSourceChecks` failures remain
an unfinished actual-source integration task, not a resource-budget diagnosis.

At 03:24 UTC, the lead launched a separate read-only Fable 5.2 Max design
assessment of that legacy scalar-reader integration, on frozen `d0a103de04`.
Managed run `20261202T032431-778ca461a787` verified the applied model/effort
before submitting the prompt; no verdict is yet claimed. Its local packet is
`tmp/claude-reader-correspondence-444-20261202/` in the root checkout. The
shared allocation is condition-source work on CPUs 0–3, Main on 4, package
control on 5, Claude on 6 and lead checks on 7. All use managed allocations and
inherited affinity. No Worca workflow is used.

Remaining: the ordinary/expression package routine fold and final source
endpoints, legacy scalar/condition source correspondence, complete native and
Lean assurance, final applicable regression/Rosetta work and independent
readiness review. PR #466 stays draft. The owner has not authorized the feature
merge.

## Mixed package frames and complete native audit — December 2, 03:48 UTC

The original single-file Main execution proof is integrated as `2c21a28825`
from worker `78cf0a4111` / run `20261202T032758-baa07287a458` (1,209 audited
modules / 95,316 declarations). Both output shells reach the final `end Main;`
and exact EOF, with selected process-argument effects and invalid-input rejection.
Full-token correspondence is still being assembled; this is not a complete
source or capability checkpoint.

Ordinary package frame recovery (`ca7845594c`, integrated `849f884a5e`) passes
`20261202T033649-6d8ed79d9ceb`: 1,189 modules / 92,901 declarations. The original
local and output-initialization traversals supply the post-output frame.
The source-order mixed frame fold, `8321f28f1c`, passes combined run
`20261202T034020-4d77ae04170e`: 93,791 declarations, including the condition-worker
slot proofs. The initial interface proof now derives immutable declaration
domains from the initial typed metadata, unchanged declaration projections and
the final executable metadata check. It does not assume final metadata typing
(`980506089e`, integrated `de45e37e5b`; run `20261202T034236-677ceb00f26c`,
871 modules / 75,260 declarations). The enclosing actual package-history theorem
at `d96d85b0e7` derives that final typing and every routine frame;
`20261202T034528-a737f425f814` passes 93,172 declarations. Each focused check
used CPU 5 or 7, one managed worker/thread, and only the three permitted
foundations. These are cached focused checks, without kernel replay.

The [terminal-run index](resumed-0348-run-index.json) and artifact manifest retain
the successful and failed attempts separately. The initial frame-fold failures
were missing namespace/import declarations and a dependent parameter's binder
order; their corrected checks passed. The retained-helper bridge now being
factored is not yet validated. Earlier failed complete checks remain failed.

The [native helper coverage](resources-20261202/native-repair-coverage-20261202.json)
maps all 18 original failure sites, strengthened callees and affected callers
to successful complete-helper checks. With the native sources frozen at output
profile SHA-256 `34dad57ba1969d4fcea502d394ed77b4b0b674829877c204c4c858d11c394230`,
the complete native audit started as `20261202T034213-27109db2e7a1` on CPUs 0–3
with four automatic workers. It has reached flow analysis/proof; **no terminal
outcome is claimed**. The [cache transfer](resources-20261202/complete-native-cache-transfer-20261202.json)
names the compatible repaired focused and prior-full cache seeds, matching
tools/policy/lock, copied key counts, input differences and private destination.
Original seeds remain unchanged. The preparation's first attempt stopped on
unclassified temporary cache files before copying; the repaired preparation
excluded those temporary files and completed. Solver limits are unchanged.
The private native tree differs in generated absolute paths and Alire registry
settings; native source, scripts, project and locked tool identities agree.

The [read-only Claude design review and implementing response](../../reviews/review-scalar-reader-correspondence-20261202/README.md)
confirm that the obsolete expression-source equations cannot be fixed by
refreshing pins. Retained helpers are being separated from the new physical
reader; interval cells, second masks, flow contexts and call catalogues remain
required domains. Full-source run `20261202T034418-1fcce333c3e7` is rebuilding
the final output-body certificate on CPU 6, followed by the prepared condition
source checks. Neither has a claimed terminal result here.

Remaining delivery work includes the actual mixed package routine library,
complete physical reader and consumer source bindings, final program endpoint
assembly, the complete Lean audit, regression/Rosetta reconciliation and
independent implementation review. The native audit runs concurrently with
this Lean work within the host's eight-CPU allocation. PR #466 remains draft;
feature merge requires the owner's separate instruction.

## Retained helper and physical callable prefix — December 2, 04:00 UTC

Commit `43544e7542` separates the six retained lexical/name helper equations
from the obsolete expression-reader bundle. `ScalarExpressionHelperSourceBridge`
binds them to the current `PackageSource.Checked` source and provides a concrete
witness without reader equations. Its attribute theorem interprets the actual
five-field `fullArrayAttributeBody`: both the value projection and `No_Reads`
follow over the complete native precondition, including failed shape queries.
The effect/callee helper consumers now use that smaller bundle. The two later
call-chain consumers and model-library constructor have matching wiring edits;
their complete dependent validation still awaits the legacy reader repair.

Commit `f38ef062fc` constructs an expression callable successor from the actual
physical completion result, using the earlier declaration-catalogue equivalence.
The ordinary package local invocation (`eb90edb67f`, integrated `d59d9e2520`)
executes specification constants, bound formals and local declarations over
every actual input permitted by the routine signature. Its original worker
run `20261202T035314-9c7101bc58aa` passed 1,193 modules / 92,912 declarations.
The combined delivery check `20261202T035829-06c643c71d08` passes **1,222 modules /
96,971 declarations**, including both helper consumers and both callable steps,
with the three permitted foundations. This is a cached focused build and fresh
imported-declaration audit on CPU 7, not a complete capability audit or replay.

The [terminal-run index](resumed-0400-run-index.json) retains 17 successful and
failed attempts completing between 03:48 and 04:00 UTC. The helper's first
attempt had duplicate-docstring/structure syntax errors; it still completed the
independent authoritative scalar-package source check in 234 seconds. Later
short failures were a missing namespace qualification/import. One build and
axiom audit passed but the runner rejected the attempt because the lead added
an unrelated proof file during verification. That attempt remains failed; the
stable combined run above passed the final input comparison. No solver-limit
change was involved.

Prepared commit `17b25cfcd2`, integrated `acb2af6694`, adds authoritative Main
(single-file and packed), declaration-dispatch and initializer source targets.
Their nine field groups and six public spec checks passed worker checks over
frozen helper fragments/the complete spec. The two official full-body targets,
`Silver.ScalarInitializerMainSourceChecks` and
`Silver.ScalarInitializerObjectSourceChecks`, still await the shared final
output-body certificate; fragment success does not establish full-source
extraction uniqueness. The general physical reader/mask adapter remains in
progress in the Main worker.

The complete native audit `20261202T034213-27109db2e7a1` and output-body
certificate `20261202T034418-1fcce333c3e7` remain active. At 03:52 UTC the native
worker verified every thread of its 93 live descendants on CPUs 0–3, retaining
canonical solver limits. Its launcher inherited an 8 MiB soft stack, unlike
the focused native checks' 16 MiB; this proof-only run is preserved and later
compiler/regression execution must use the documented 16 MiB. Root CPU 7 is
now temporarily assigned to a separate condition-model check while CPU 6
continues the certificate, with no overlapping reservation. Final mixed
ordinary callable construction, physical reader/source joins, program endpoint
assembly, complete Lean/native outcomes, regressions/Rosetta and independent
implementation review remain required. PR #466 remains draft.

## Physical defaults and ordinary invocation — December 2, 04:30 UTC

The ordinary invocation now runs original local declarations and output RHSs,
installs the resulting values at their original defining addresses, and reaches
a fitting body runtime for every permitted input. The output expressions are
checked even in uncalled bodies. The returned writable rows are recovered in
signature order and retain their declared output domains. These are the focused
successes `20261202T041301-a9921e9ed346`, `20261202T041714-66d383e0a936`,
`20261202T042029-3080989e7fbe` and `20261202T042737-11bd1fe4d242`; the last audits
1,202 modules / 93,084 declarations. The corresponding delivery commits are
`8352a534db`, `67087c86a9`, `0a8c6fabe6` and `922746f83d`. Body execution,
locality and the constructed ordinary callable-library successor remain open.

Commit `24f535832a` derives initial state-schema validity from the final
executable metadata check and the original preserved state table. It also proves
that the current complete package-object tree's nonlocal branch has the existing
value semantics and an empty read mask, over arbitrary callback values.
`20261202T042042-a27cdd0fc108` passes 93,188 declarations. The proof splits the
name, type and value continuations; earlier whole-expression simplification
attempts remain failed in the run index.

Main-worker `fc7e375d10`, integrated as `0fa5c6bc8e`, constructs the recursive
physical scalar reader using the current atom, group and subscript trees. Its
`default_table` and `default_scalar` theorems recover all four value fields and
an empty read effect for the actual default frame, retaining every sign and
array-read mode. The more general quiet-result theorem permits arbitrary
physical interval cells and independent masks under no-user-call/no-watch.
Run `20261202T042722-6d96f2a6bfbf` passes 32,491 declarations. This is not yet
the full independent-callback source-induction theorem: that connection and
its native worker transport are still being constructed. The public scalar
source facade and its consumers are being migrated; no completed source
correspondence is claimed by the default projection alone.

The [terminal-run index](resumed-0430-run-index.json) and artifact manifest retain
50 successes and failures ending between 04:00 and 04:30, including the earlier
interval-valued condition-tail success `20261202T040545-cedaf127bc10`
(535 modules / 45,952 declarations). Focused successes use cached builds and
fresh declaration/axiom audits with the three approved foundations; none is
kernel replay or complete capability assurance. Failed attempts remain failed.

The complete native run `20261202T034213-27109db2e7a1` remains active on CPUs
0–3. A live lead check found 115 processes / 116 threads, all confined to that
mask, with no exception. No new solver-limit failure has been reported; the
canonical 60-second / 1,000 MB policy is unchanged. Certificate run
`20261202T034418-1fcce333c3e7` remains on CPU 6; changed `OutputBodyLines2` and
`OutputBodyLines1` have completed in 997 and 904 seconds. Neither long run has
a terminal outcome here. Main uses CPU 4, ordinary package construction CPU 5,
and condition-focused checks CPU 7. Full reader/condition/source integration,
program endpoints, complete Lean/native outcomes, regressions/Rosetta and final
independent review remain required. PR #466 is still draft; merge requires the
owner's separate instruction.

## Independent reader contracts and ordinary library — December 2, 04:55 UTC

The original ordinary invocation now has checked return values, source-derived
block shapes, two-run locality and an executable library entry. Worker commits
`3ae4b53e74`, `fc82c02577`, `ffaaca40bc` and `15db39eeae` integrate as
`3ef45d3f71`, `b1cb1b8d1c`, `71669bc5cd` and `66fd4bc07c`. The final library focus
`20261202T044952-6a4f9c7b6db7` passes 1,211 modules / 93,230 declarations. It
constructs the original local/output/body/return execution for every fitting
invocation, its write frame and locality, and preserves earlier function and
procedure dispatches. This is an ordinary-successor result; the combined
package-unit prefix and final application endpoint are still being assembled.

The generic source-order fold `bf7774a685` passes
`20261202T044301-98e8107c8657`, auditing 93,185 declarations. The subsequent
combined ordinary/expression fold check `20261202T045343-52208a14e2db` is active
at this cutoff; it is not included among the terminal results below.

Worker `0b4460bae2`, integrated `dc05ae5167`, interprets the individual physical
reader declarations with independent imported callbacks and separate executable
worker/ghost-model functions. `physical_read` derives their public result from
these bodies and verified worker contracts; `default_witness` constructs the
premises, and `physical_default_table` recovers the value-only caller for every
permitted position, sign and array-read mode. The worker's final focused run
`20261202T044604-5040c13832e0` audits 33,005 declarations. The public scalar
interface migration `e131c9e68c` then passes
`20261202T045006-9daf949c3de5` (340 modules / 40,021 declarations). Its witness
identifies the callback with the physical result projection; it no longer
assumes equality of the whole reader with the desired grammar. Independent
inspection by the physical-reader worker found no additional circularity or
narrowed default-caller domain. Two earlier integration attempts failed on
identifier/field syntax and an already-closed goal and remain failed.

The raw mixed Integer grammar previously preferred a visible callable over a
qualified scalar row. Ada selects the scalar first. Worker `5c5ff31e3e`,
integrated `450f89731d`, follows the actual atom selector, proves no fallback
after a selected call fails, and includes a kernel-checked `P.F` overlap control.
Run `20261202T044823-9437206d1efc` audits 35,203 declarations. This is a Lean
model/source-domain repair: no admitted-program counterexample was established,
and no Ada bytes or language rule changed. The direct guard-name consumer has
the matching constructor adaptation in the running combined check.

Worker `efc5a23797`, integrated `84ae4cf76d`, adds original Boolean/primary/relation
interpretations and localizes the two scalar operands' call tables before
combining them. The routed-input focus `20261202T045223-ddc0f173916f` audits
47,014 declarations. The earlier fragment check failed because its extractor
expected a qualified return type while the four actual functions return plain
`Condition_Result`; the corrected exact fragment remains a separate running
check. Its eventual success will not replace authoritative full-file checks.

The [terminal-run index](resumed-0455-dec2-run-index.json) retains the 38 attempts
ending after 04:30 and through 04:55: 15 successes and 23 failures. The manifest
adds 82 compressed primary artifacts; earlier individually archived results are
preserved. These are focused cached builds with fresh axiom audits and only the
three permitted foundations, not kernel replay or complete assurance.

Complete native `20261202T034213-27109db2e7a1` remains active at the unchanged
60-second / 1,000 MB solver policy. A live lead observation found all 71 threads
of its 70 current processes confined to CPUs 0–3. The certificate process's 15
threads were all on CPU 6; no affinity exception was observed. The host reports
eight CPUs and allowed guest CPUs 0–7. Since the preceding checkpoint, output
certificate chunks `Lines0` and `Lines3` built in 964 and 985 seconds. The
certificate's complete result remains pending. Current condition/source bridges,
the changed package object ABI and old public source aggregates still require
integration, followed by program endpoints, complete assurance, applicable
regression/Rosetta coverage and independent implementation review. The feature
remains incomplete and PR #466 remains draft.

## Package program and current physical contracts — December 2, 05:30 UTC

The [terminal-run index](resumed-0530-dec2-run-index.json) retains 17 attempts
started from 04:53 through this cutoff: eight successes and nine failures.
This also retains the three previously active fragment/prefix attempts omitted
from the 04:55 packet. Every failed attempt remains failed. These are focused
cached Linux builds with fresh axiom audits, without independent kernel replay
or a complete assurance claim.

| Integration | Focused evidence | Result and boundary |
| --- | --- | --- |
| `6527267314`, original mixed package prefix | `20261202T050522-1d12044ba227` | 1,265 modules / 96,057 declarations. Constructs the callable environment from original ordinary and expression completions. The preceding combined attempt failed on type inference and remains retained. |
| `ce3003efb2`, scalar condition and structural guard | `20261202T051037-7e070ae86455` | 34,551 declarations. Retains the physical discriminant, both flows and both operand read effects; checks every `readsBounds` argument. Full-file source checking remains pending. |
| `35966eb85d`, Character condition | `20261202T051730-f593f74df3f3` | 51,875 declarations. The original source fragment matches the typed current Character comparison, including both read effects, catalogue and policy. |
| `7499cd659e`, full condition-model contracts | `20261202T052136-f1e230e68c31` | 59,429 declarations. Checks all five model declaration/implementation headers and the tail contract against the original contiguous excerpt, and compiles the migrated native source requirements. The final full-file selectors remain pending. |
| `aa0ce7ba3e` / `e868ec115b`, package global/local object | `20261202T045357-0084e2e305c2`, `20261202T052116-2b6131c01a2a` | The latter audits 91,003 declarations. Keeps the complete physical scalar forward contract, all default arguments, empty global read effect and catalogue-aware local result. A prior attempt selected the wrong `Environment` type; qualification repaired it without changing the domain. The separate authoritative object source target is prepared but has not passed. |
| `9b51b72430`, application program construction | `20261202T052651-e86141cff791` | 1,353 modules / 99,418 declarations. `Analyze_Application` acceptance supplies the original mixed package history and one callable library before quantifying over all raw process arguments. The separate ordered-initialization endpoint and current source bindings remain required. |

The original condition-model fragment check
`20261202T045310-d2a9003428ca` also passed, auditing 50,640 declarations. The
application endpoint's first combined attempt reached stale source imports and
an omitted direct object-library import; its core program theorem is now
checked separately while the ordered-elaboration/source consumers are repaired.
The Boolean leaf and original scalar comparison joins are still in focused
iteration. No failure in this table was resolved by narrowing a declared domain
or raising solver limits.

Complete native `20261202T034213-27109db2e7a1` is still active on CPUs 0–3,
with no terminal outcome. Output certificate `20261202T034418-1fcce333c3e7`
continues on CPU 6; six of its eight chunks have reported success. The lead's
point observation of 99 live proof-related threads found no affinity outside
guest CPUs 0–7. This is a point observation, not a peak-memory or continuous
monitoring claim. The host detects eight CPUs. No 4,000 MiB experiment or global
solver-policy change has been needed after the focused native contract repairs.

The complete output source pin and the old predicate source aggregates are
being migrated together with their current semantic counterparts. A declaration
removed from Ada cannot remain an actual-source assertion merely because its
old mathematical model is still useful. These edits remain unvalidated at this
cutoff. The complete Lean/source audit, final regression and Rosetta
reconciliation, and independent delivery review remain outstanding. PR #466
is draft; no merge or supported-capability claim is made.

## Current reader and caller integration — December 2, 06:03 UTC

The [terminal-run index](resumed-0603-dec2-run-index.json) retains sixteen
attempts started after 05:30 and completed by this cutoff: five successes and
eleven failures. The artifact manifest includes their original events, logs
and available focused audit records. Failed attempts remain failed.

| Delivery integration | Worker evidence | Scope and remaining boundary |
| --- | --- | --- |
| `12064a7cd3` (worker `66cfa89914`) | `20261202T053015-e977926e8e73`, 133 modules / 15,454 declarations | Both hiding masks and source-selected local/package function heads, checked on an exact excerpt. Full-source consumer integration remains pending. |
| `04202f3092` (worker `93973d546c`) | `20261202T054537-7c2fb318f4bf`, 830 modules / 73,380 declarations | Both scalar condition targets, flows and read effects from reached operands. The old wrapper is retained without narrowing its input domain. |
| `cd9b9120cf` (worker `e0b183eae4`) | `20261202T054746-7399b4c9a763`, 572 modules / 50,868 declarations | Boolean leaf and interval-valued Boolean component, including the exact 91-line excerpt. Authoritative full-file binding remains pending. |
| `5324dc3c5d` (worker `d16569c695`) | `20261202T054903-7e60d763c001`, 107,643 declarations | Current global/local package object calls, complete Compose result records and default scalar/array bound readers. Public scalar interpretation lemmas moved into `ScalarExpressionImportMeaning`; they were not removed. |
| Worker-only `b931a48c3f` at this cutoff | `20261202T055616-bde5b691e578`, 573 modules / 50,654 declarations | Original Boolean literal/object read masks and watched-object flag for all catalogue roles. Delivery integration and the array/function arms remain pending. |

Run `20261202T054054-9c4727bbb969` compiled the text-contract module and its
4,043-token exact source fragment (686 seconds), then failed the shared proof
inventory check before the fresh audit because the lead added independent draft
modules during the run. It is not a successful validation. The runner diagnostic
records the cause and the next frozen-input check. The lead's process sample
observed `VmHWM` 27,287,704 kB (about 26 GiB); no OOM or configured memory-limit
failure was observed. Subsequent worker excerpts use separate per-helper checks.
The follow-up batch is frozen, but has new String worker tactic errors; its
productive fragment recompilation is being preserved while an isolated worker
repairs those proofs. This is not a solver-resource diagnosis.

At this cutoff all eight chunks of the unchanged output source certificate
had built; the join and fresh audit were still running on CPU 6. Complete
native verification continued on CPUs 0–3 with no terminal result. The host
detects eight CPUs, and the observed proof threads remained within guest
CPUs 0–7. The source and contract repairs preserve the existing 60-second /
1,000 MB native solver policy; no 4,000 MiB comparison has been needed.

These remain focused cached builds and fresh scoped axiom audits, not a
complete Lean/source checkpoint or independent kernel replay. Current source
facades, ordered program initialization, final native and Lean assurance,
regression/Rosetta reconciliation and independent delivery review remain open.
PR #466 remains draft and the feature is incomplete.


## Static-bound and reader integration — December 2, 06:50 UTC

The [terminal-run index](resumed-0650-dec2-run-index.json) retains 39 attempts
started after 06:03 and terminal at this cutoff: 14 successes and 25 failures.
The original events, logs and available audit records are compressed and hashed
in the existing artifact manifest. Failed attempts remain failed. These are
focused cached Linux builds with fresh scoped axiom audits, not a complete Lean
checkpoint or independent kernel replay.

| Scope | Successful focused run | Result and remaining boundary |
| --- | --- | --- |
| Full-source condition tail and workers | `20261202T060944-01b0c19e1e79` | 127,291 declarations. Checks the current condition source against the complete certified output-profile body. Broader scalar/String/Boolean semantic joins and final facade integration remain separate. |
| Complete text-atom contracts | `20261202T061335-932f4844f612` | 46,349 declarations. The frozen-input recovery passed the original source excerpt and fresh audit. This replaces neither the failed inventory-changing attempt nor the pending complete String-source check. |
| Current array contracts and executable loops | `20261202T061540-66ade502101e` | 65,037 declarations, six fragment targets. Worker `889253bbea` checks complete contracts and relates both aggregate loops to their ghost recurrences; the shared Compose candidates still need full-file validation. |
| Call formals and argument tail | `20261202T062102-453ea2bd291f` | 46,753 declarations. Both original source fragments pass; complete source selectors are running separately. |
| Boolean array component | `20261202T064043-e4e01af9a023` | 52,021 declarations. Worker `062b2aab83` covers success, rejection, both operand budgets, closing cursor and complete reads under the recursive Integer reader result. |
| Static-bound atom | `20261202T064433-b6db8003a957` | 32,530 declarations. Delivery `43fc48a41d` proves that default-catalogue static observations ignore arbitrary physical cell stores and child readers. Calls are excluded by the actual catalogue role; indexed components are nonstatic even with singleton values. |
| Recursive bounds and declaration call sites | `20261202T064810-7e84505ddfc5` | 800 modules / 65,286 declarations. Worker `b51472dfec` composes the atom with every operator/group and both anonymous bounds, singleton choice and accepted/rejected array declarations. Delivery integration is pending at this cutoff. |
| Original written call inputs | `20261202T064714-dfa4c48b90a0` | 35,796 declarations. Worker `569c49c652` derives named/positional input checking from original call and argument readings, including nested checks and formal-order permutation. The specialized consumer remains in progress. |

Complete native run `20261202T034213-27109db2e7a1` remains active on CPUs 0–3.
All 18 previously unresolved native sites passed complete-helper checks after
contract-fact repairs at the unchanged 60-second / 1,000 MiB policy, before this
full run began. No residual memory-cap failure has yet called for the proposed
4,000 MiB comparison. The root's live observation confirmed eight detected CPUs,
all observed proof process/thread affinities within guest CPUs 0–7, no affinity
exception and about 55 GiB available memory. Lean streams use the remaining
CPUs with distinct workspaces; their combined reservation stays within eight.

A subsequent projection review found that the old Lean `invalidApplication`
helper retained read/write masks whereas native `Invalid_Body` clears them.
`Mixed.Basic.invalid` already models the native reset. The application helper
and dependent failure-path proofs are being corrected; no Ada change is
selected. This unresolved correspondence repair, current source facades,
ordered initialization, complete native/Lean results, final regression/Rosetta
coverage and independent delivery review still block completion. PR #466 remains
draft and merge requires the owner's separate instruction.

### Current source-interface review — December 2, 07:25 UTC

A read-only comparison of the delivery's pending source-interface migration
with its earlier checked requirements found omissions requiring repair within
#444. The declaration subthread reports runtime `gpt-6.2-astra` at Max for this
review. A separate lead inventory of 75 changed/new Output_Profile helper
declarations was used only as a search aid: literal-name searches miss dynamic
selectors and do not establish a gap by themselves.

| Interface | Disposition at this checkpoint |
| --- | --- |
| String atoms, step/tail, literal and argument acquisition | Complete-file run `20261202T064542-371ea9ddb782` passed its fresh audit at 07:20:49, covering 132,702 declarations; delivery `fc16329898` commits the corrected worker fragment and full-source transport. The worker and contract fragment builds took 763 and 786 seconds respectively. |
| `Binary_After` and twelve scalar forward specifications | Worker `bb582f2f1f` / delivery `c868d617cc` adds the current two-level operator interpretation and all previously omitted specifications. Focus `20261202T071855-342a90d3360a` passed 32,741 declarations on original excerpts. Full-file transport and the interpreted postconditions remain in progress. |
| Group cursor/mark helpers and `Initialization_Context` | Existing loop/initialization semantics are retained. Their own current source selections, group contracts and connection to caller domains are being added; references to a helper's name alone are insufficient. |
| Function signature/formal getters, limit, package/input associations | Covered by `FunctionHeadNative.actual_formals_checked` in full-source run `20261202T063025-44d668351bf7`: 653 modules / 136,867 declarations. Delivery `618020af6a` also replaces retired name-scanner claims with the current checked actual/sibling-identity interface. No duplicate proofs selected. |
| Lower condition models, Character and Boolean component/leaf | Full-source run `20261202T065431-6f0c22766774` passed 610 modules / 132,726 declarations, integrated at `e3c2e82086`. The current semantic relation-to-worker join remains separate. |
| Current predicate source interpretation | The old `Native.DefinitionEquations` over value-only initializers cannot serve as the interpretation of the new catalogue/policy/interval-cell/read-effect interface. Construct the current relation premise from original readings and the full worker contracts; retain old lemmas only on their justified subdomains. No arbitrary successful-result premise is selected. |
| Failed/default body records | Origin/main `91bc7c0074` stored masks on outer `Application_Scan`; retaining them in its invalid helper agreed with that representation. Feature commit `77f09d525d` moved masks into `Body_Scan`, whose invalid constructor clears them. Repair the raw records and old helper accordingly, including `Body_Of_Model`. The accepted effect endpoint has a nonzero-result premise; no accepted-program behavior change has been found. Generic failed/successful calls need the actual invalid-result-or-inclusion statement. |
| Character/String operand budget | The two-sided text relation proof exposed missing restrictions in `TextHead.read` / `readTextCondition`: native accounting reserves the string prefix for an indexed Character and accumulates operands across the String expression. Restore that existing accounting in the model, preserving the independent budgets of nested call actuals. Native code and the language limits are unchanged. |

`Refine_Slot_Into` is covered by native complete-helper verification and the
verified whole `Read_Relation_Into = Relation_Model` contract. The source path
interprets the checked `Scalar_Condition` and `Refined_Flow` bodies through that
contract; it does not add the imperative helper as an unconstrained semantic
premise. The complete native run remains active. The table records required
work and focused successes, not a completed source-correspondence or capability
claim.


### Source and semantic integration — December 2, 07:40 UTC

The [additional terminal-run index](resumed-0735-dec2-run-index.json) retains
25 further terminal attempts: 15 successes and 10 failures. This includes
runs that started before the earlier cutoff but finished afterward. All 64
new/updated compressed artifacts were checked against their uncompressed
manifest lengths/digests and retained producer bytes. Failed runs remain failed.

- Combined bound/call/input/native-interface model integration passed
  `20261202T072307-4dc9770a5bdb`, with 75,453 audited declarations. It predates
  the failed-body mask repair and is not validation of every current proof byte.
- Complete failed-body effects/masks passed
  `20261202T070815-e1b6bd07a51e`, with 573 modules / 58,001 declarations;
  worker `9964e79b7a` is integrated as `a67896f935`. The general statement now
  allows exactly the native invalid result or incoming-effect inclusion;
  the successful public endpoint retains its nonzero-result premise.
- Current classifier/scalar/text-pair interpretations passed
  `20261202T072243-e3a50a5f9eb1` (831 modules / 73,576 declarations), and the
  complete-source classifier passed `20261202T072450-9ae50e1e246a`
  (570 modules / 127,583 declarations), integrated as `eb53d1b683` and
  `44ce4d98f5` respectively.

Root-owned unused trial modules were preserved under
`tmp/444-obsolete-trials/`, outside the final proof inventory. The shared
source-candidate batch began at 07:39 UTC on CPU 6 with its complete proof
inventory frozen. The current predicate interpretation, raw/default-body
source projections and twelve reader forward-contract bindings remain in
progress in separate workspaces. Complete native verification continues on
CPUs 0–3; the remaining proof lanes use CPUs 4, 5 and 7. No new native cap
failure has been reported, and no solver-budget change is selected.

### Reader domains and String interpretation — December 2, 08:20 UTC

The [additional retained run index](resumed-0815-dec2-run-index.json) contains
116 terminal attempts not previously in the artifact manifest: 31 successes
and 85 failures. Of these, 94 are earlier December 2 attempts backfilled from
the original managed records, and 22 started after 07:30. This is an artifact
inventory, not 116 new proof runs or a count of unresolved obligations.

- Group/context full-source checks and the twelve reader contracts' meaning
  passed `20261202T075358-068b5f7255e2`, 576 modules / 127,546 declarations.
- The corrected physical cursor, group-count and interval-cell domains,
  affected package/array-bound callers and five read-policy predicate excerpts
  passed `20261202T075904-221154fdc303`, 1,064 modules / 92,247 declarations.
  The separate complete-file reader/policy transport subsequently passed
  `20261202T080155-d5006741b6e8`: 579 modules / 127,781 declarations.
- Every checked original Character operand now supplies the physical reader's
  cursor, count, nonliteral flag and full read effect. Focused run
  `20261202T080225-4a2b3e6c28f3` passed 594 modules / 51,852 declarations.
- The lead's new String-worker interpretation derives the independent native
  tail and executable expression from the checked step/body equations and
  functional postcondition. Declaration-thread review required the native
  fixed-size read-mask constraint in addition to `NativeScan`; that constraint
  and successor preservation were added. Managed direct Lean check
  `20261202T081140-d2d1b76906f9` passed. This is an experimental draft check,
  not a focused module/axiom audit or a completed caller integration. Four
  preceding elaboration/termination-tactic failures remain failed.

The source-candidate run on CPU 6 has a stale `Expression_At` header assertion;
its replacement uses the current complete functional contract. The run continues
useful independent work with its proof inventory frozen. Its two expensive
String excerpts built in 706 and 734 seconds. These object builds do not make
the enclosing failed batch successful.

The current source interfaces and ordered single-unit/packed-package entry
connections still require integration. In particular, the old value-only
Compose equations cannot be attributed to current catalogue-aware readers
merely by checking the new source tokens. The current full-result interpretation
is being connected explicitly. Complete native/Lean audits, final applicable
regressions, Rosetta reconciliation and independent delivery review remain open.

The [08:20 native subattempt observation](resources-20261202/README.md#partial-complete-run-observation--0820-utc)
records three Z3 memory-limited attempts whose corresponding goals Alt-Ergo
proved. The full native audit remains active. No solver policy changed.

At 08:24 UTC, the lead interrupted the source-candidate batch after its reusable
String fragments had completed, to combine the stale-header fix with the
validated physical-domain changes before repeating affected source checks.
The managed outcome of `20261202T073918-5e03811456da` is **interrupted**;
its earlier header failure remains in its retained log. Native verification
was untouched. The scoped worker commits through `a9a8b9d285`, `4811a152c1`
and `144839b981` are integrated in delivery `dcd7bd62e3`.

The [cache-transfer records](source-interface-integration-20261202/)
identify both donors, exact source closures and copied artifacts. Only seven
of fourteen Control families and one of seven reader families matched the
combined recipient: 128 files in total. Newer recipient failure-mask and
reached-reader imports excluded the others; no stale closure was promoted.
The next managed run must freshly audit every reused object it depends on.
The lead started a frozen focused batch for the new String interpretation,
the corrected header, Character reading and reader-contract meaning on CPU 6.
Other source/entry work continues in isolated worktrees.

### Current String interpretation and conditional slices — December 2, 08:44 UTC

The combined focused run `20261202T083123-9f78908b99a2` passed its fresh
module/axiom audit: 609 modules and 52,739 declarations. It covers the current
String worker interpretation, corrected `Expression_At` contract selector,
Character reading and reader-contract meaning. Its build took 182.596 seconds
and audit 4.933 seconds on CPU 6. Delivery commit `6e571cb4ac` records the
String proof and header repair. Native step domains retain canonical read
effects and include failed and already-complete states; complete fixed-call
preconditions remain the caller's responsibility.

Character comparison and joined text-operand interpretation passed worker run
`20261202T083118-84d5f2411f18` (51,893 declarations) and integrated as
`788988a4a6`. The comparison proof preserves both operand failures, joined
effects and returned flows. The subsequent conditional-slice repair integrates
as `396b3f015f`: the Lean grammar now carries the existing Ada requirement
for static endpoints at each guarded slice position. It does not change
native admission or the language rules. Managed run
`20261202T083736-ddad6f1fbaf4` passed five targets, 606 modules and 51,374
declarations; regression run `20261202T083653-5f53de19c284` passed the eight
left/right/reset/static slice cases under one unittest identity.

The earlier 116-run backfill and subsequent focused outcomes are retained
with their original statuses. Added compressed artifacts were checked against
their uncompressed lengths/digests and producer bytes; the partial native
report's producer is itself compressed and was compared after decompression.
The snapshot does not assert that the full native audit has finished.

At the 08:40 observation, full native run `20261202T034213-27109db2e7a1`
remained active on CPUs 0–3. Its 79 emitted reports contained 14,505 proved
records and no undischarged proof record; the output-profile report remained
pending. The three recorded Z3 memory-limited attempts were still discharged
by Alt-Ergo. Source facades, complete single-unit/packed entry connections,
final native and Lean assurance, applicable regression/Rosetta reconciliation
and independent delivery review remain open. PR #466 remains draft.

## Single-Main source endpoint and ordered package values — December 2, 09:52 UTC

The single-Main source/selector result in `b45f755cf7` was checked in worker
run `20261202T091837-e354bee32e88`: 1,178 modules and 176,886 declarations,
against both complete Output_Profile files. It joins the original accepted
form, public flags and callable tables with its declaration/body execution for
every process argument. This is a focused source/semantic result, not the final
whole-language external-tool pipeline or complete Lean audit.

Control's `2831886be2`, integrated as `4a365a12ae`, derives the original public
and private initializer stores for the packed application. Its focused run
`20261202T093259-02102b1747a6` passed 1,545 modules / 117,121 declarations.
Run `20261202T093903-589978150547` then passed 259 modules / 110,943 declarations,
including all four static Boolean reader bodies and headers against the full
Output_Profile and the corrected validity fragment. The latter source commit
`06738e170e` is queued for integration after the frozen delivery check.

The delivery union `20261202T091954-1b66da51f73f` passed its selected targets and
fresh axiom audit (189,904 declarations). The follow-on source-facade run
`20261202T094017-fcd635900b77` remains active on CPU 6. The single-Main cache
transfer reused only four module families / 64 files whose complete dependency
closures matched; the donor manifest and transfer record are retained under
`source-interface-integration-20261202/`. The four nonmatching families were
excluded. The follow-on run freshly audits the integrated dependency scope;
no kernel replay is claimed.

String-prefix commit `ea8251040b`, integrated as `3738e0c043`, adds the exact
elaborating-prefix condition. Its retained native regression method exercised
20 explicit checks; the earlier eight-case exploratory probe was not that
regression. An independent internal review of the prefix model found no model
blocker, but confirmed the remaining two-way String scanner proof obligations
and identified a documentation ambiguity about the definitely-empty prefix.
The review is retained under `string-prefix-observation-20261202/`. A separate
native geometry equality passed `20261202T093905-0dbe6f144319` after three retained
failed elaboration attempts; its integration and full scanner replay remain
pending. These are Lean proof-development failures, not native solver limits.

The current compiler build `20261202T094015-2da869dd07b2` passed. The catalogue
was regenerated by that binary after one descriptive emitter-string addition;
the complete catalogue-unit native focus `20261202T094130-879e46d201a6` passed
all 33 checks. The new field and language paragraph describe an existing
admission restriction. They still need the reviewed clarification that last-index
arithmetic is confined to a possibly nonempty previous prefix. A requested
catalogue regression was refused by the managed workspace lease while Lean
uses the same workspace; no tests ran, and it is queued after that lease ends.
The frozen complete native worker remains untouched. Its eventual applicability
comparison must account for the catalogue-only source change separately.

The [09:48 run index](resumed-0948-dec2-run-index.json) retains terminal outcomes,
including failed attempts, with original managed evidence. At 09:38 the complete
native audit still had 80 emitted reports / 14,562 proved records, with no
unproved record in those reports and Output_Profile still pending. The three
known Z3 memory-limit subattempts were discharged by Alt-Ergo. All eighteen
original failures and affected native callers remain repaired at unchanged
60-second / 1,000 MiB policy; no 4,000 MiB comparison was needed.

Current package source integration identified stale copies of the old completion
and object source interfaces. Current checked readers must replace those
interfaces without attributing their source equality to the old callable model.
The retained `current-endpoint-design-0948.md.gz` names the remaining exact
schema inventory, source-reading uniqueness and external-tool composition work.
A current `Program` execution theorem alone does not migrate the old
`OriginalTools.Context` pipeline. Complete package source closure, full String
correspondence, final combined native/Lean validation, regression applicability,
Rosetta reconciliation and independent delivery review are still outstanding.

## Retained source inventories and reading agreement — December 2, 10:55 UTC

The [current endpoint design review](../../reviews/review-scalar-current-endpoint-20261202/README.md)
and #470 response are published at `0dd6f6430c`. The review found unfinished
source-selection requirements in this draft, not a shipped-main defect.
The [new terminal index](resumed-1055-dec2-run-index.json) retains 56 focused
Lean attempts: 21 successes and 35 failed proof-development/elaboration attempts.
Their original outcomes and logs remain in the artifact manifest. The following
fresh module/axiom audit totals were recounted from each retained log; all passed
with only `propext`, `Classical.choice` and `Quot.sound`.

| Result on worker inputs | Run | Modules / declarations |
| --- | --- | --- |
| Every original package routine row, ordered library successors and check inventory, including uncalled routines | `20261202T103329-3b028d0515d5` | 1,358 / 99,803 |
| Whole-file package Main, declaration and signature source checks | `20261202T103430-4dd011c4c1c5` | 1,207 / 178,263 |
| Complete interpreted condition-worker recursion, including Boolean actuals, and extracted context-free tool interfaces | `20261202T104255-cb836554ec97` | 864 / 74,347 |
| Main declaration path and fixed selected body/checks, replayed over runtime arguments | `20261202T105116-27595790d8f7` | 1,238 / 97,681 |
| Basic-statement source determinacy: identical syntax and complete successor scan at a fixed cursor and reader family | `20261202T105120-ab2100cfb04e` | 592 / 51,113 |
| Package prelude/source inventory and row agreement, still conditional on the pending anchored body agreement | `20261202T105222-aebab1026d51` | 1,363 / 188,621 |

These commits are queued for integration, not silently applied to the frozen
source-facade run `20261202T094017-fcd635900b77`. The native audit
`20261202T034213-27109db2e7a1` also continues unchanged. The expensive String
worker and String contract fragments have built in the source-facade batch;
its terminal audit is still pending. Neither active run has been restarted.

A separate required Integer join has been identified precisely:
`ScalarInitializerFlatExecution.physical_read` relates the original Integer
worker to `FlatReader.read` on its full native domain, while the condition
composition currently interprets its Integer callbacks with
`Mixed.integerResult` on the independent mixed grammar. Their complete-result
equality for calls and interval-valued cells remains to be proved. The existing
no-user-call/singleton lemmas do not supply it. The next focused check is full
unary/binary result fusion using the existing disjoint occurrence-table theorem
and exact read-mask union, before lifting through operator parsing and original
atom/group/index/call selection. This adds no desired-projection assumption,
solver-budget change or language restriction.

String-bound reconciliation also remains explicit. Actual declaration traces
retain bounds, but fitting byte stores alone do not imply the old dynamic
bounds-origin claim. Main is retaining the original declaration/argument path
for that proof. The old body-bound inventory uses path schemas plus valid
String-bound refinements; it does not require every refined String-bound check
to appear literally in the inventory. Reached-body/source correspondence still
needs to connect those schemas to the selected current program.

The continuing proof workers retain their recorded Astra Max selection; root
runtime settings and whole-team token/cost telemetry are unavailable. All
listed checks used one automatic managed worker/thread on their allocated
CPU. At 10:35, all 38 observed proof/solver threads were inside guest CPUs 0–7,
with approximately 49 GiB available memory. These are an instantaneous
observation, not a retained peak or evidence of a solver-policy change.
Final complete assurance, regression/Rosetta reconciliation and independent
review remain outstanding; the feature and draft PR #466 are not complete.

## Selected execution and actual header bounds — December 2, 11:22 UTC

The [continuation index](resumed-1122-dec2-run-index.json) retains 27 additional
terminal Lean attempts: ten successes and seventeen failed development attempts.
The snapshot was collected at 11:20:56 UTC; later attempts are not included.
Original managed logs and outcomes, including the failed attempts, are retained
in the artifact manifest. These are focused worker results awaiting integration:

| Result | Run | Modules / declarations |
| --- | --- | --- |
| Single-unit and packed Main selected before runtime arguments | `20261202T105628-945142db2342` | 1,257 / 98,845 |
| Actual ordered header String bounds, including dynamic input origins and shifted null slices | `20261202T110013-47d9a55431d2` | 1,093 / 93,747 |
| Both physical local routine producers retain the canonical length readers | `20261202T110940-5a4b21820be8` | 1,022 / 86,344 |
| Package reading with fixed public/private/routine/Main checks and observable execution | `20261202T111248-d12dd077b86d` | recorded audit: 117,351 declarations |
| Local declarations, formals and return operand agree, conditional on anchored body agreement | `20261202T111420-8a01cfeb4c02` | 790 / 65,026 |
| Complete selected Main agrees, conditional on anchored local/Main body agreement | `20261202T111538-088ddc876d10` | 1,156 / 94,413 |

The header proof replays the original declarations from arbitrary fitting
initial stores and an arbitrary initial bounds store. It preserves the actual
per-row trace and proves the final bounds are compatible with the original
dynamic argument. It does not infer bounds from byte equality alone. Remaining
header subexpression sites, Boolean/String comparisons and body-bound claims
still require their explicit connections.

Full Integer unary/binary result fusion passed in
`20261202T105749-4ea6802c97d0`. The following tail/expression proofs are still
being checked. Their failed attempts concern Lean elaboration and cursor
rewriting, not native solver resource limits. The original flat Integer worker
still needs the complete mixed grammar connection, including groups, calls and
interval-valued array cells. The current relational tool contract is being
checked separately; its mathematical model remains explicitly conditional on
the pending proof that anchored source readings agree. That condition is not
being added to the trusted external-tool assumptions or treated as discharged.

The delivery source batch and complete native audit remain on their original
inputs. The source batch has built `ComposeExpressionSourceCandidate` in
1,746 seconds and is checking `ComposeDeclarationSourceCandidate`; the terminal
module/axiom audit remains pending. At 11:21 the native audit was processing
`Basic_Body`. Its 80 finalized reports still contained 14,562 proved records,
all severity `info`, with the final Output_Profile report outstanding.

At 11:07, the observed native processes and all their threads were confined to
CPUs 0–3, the delivery Lean processes to CPU 6, and the worker check to CPU 7.
Other proof workers retain the managed CPU 4/5 allocations when active. About
56 GiB was available at the nearby memory observation. This is an instantaneous
observation, not peak-memory evidence. The unchanged 60-second / 1,000 MiB
native policy has no newly observed unresolved resource failure in finalized
reports; no 4,000 MiB comparison or global limit increase was performed.

The proof subthreads retain their recorded Astra Max selection. Root runtime
settings and total team cost remain unavailable. Final integration, complete
assurance, regression/Rosetta reconciliation and independent delivery review
are required before claiming completion. PR #466 remains draft.

## Anchored bodies and complete Integer groups — December 2, 12:00 UTC

The [continuation index](resumed-1158-dec2-run-index.json), collected at
11:59:24 UTC, retains 46 additional terminal attempts: 18 successes, 27 failed
development attempts and one interrupted attempt. All 110 indexed compressed
artifacts were checked against their manifest hashes and the original producer
bytes. Active runs are excluded, and failed/interrupted outcomes remain so. The
Main/local success `20261202T114421-32b56b229c61` finished just after this
snapshot and is retained separately in the same artifact manifest. The
interrupted `20261202T113525-c2c0cc3c97ef` was stopped to correct the ordinary
sequence copy and remove the duplicate package-consumer scope already verified
by Control; its replacement ordinary and Main/local checks passed.

| Focused result | Run | Audited declarations |
| --- | --- | --- |
| Relational current package/Main external-tool contract, conditional model | `20261202T112803-6b62c67a4687` | 117,470 |
| Complete Integer operator/expression fusion and source-reading agreement reduction | `20261202T113402-e00f1fca55b9` | 117,754 |
| Anchored application body producer, including masks and nested control flow | `20261202T113412-73046146d1bd` | 62,525 |
| Actual Integer group closing, including failure and read effects | `20261202T113457-4dcaea07134a` | 37,196 |
| Package body agreement without a body-agreement premise | `20261202T113637-3b9adaf707ad` | 117,585 |
| Complete declaration/charge and actual package wrapper source selections | `20261202T114259-aa377ce5f7e4` | 182,357 |
| Anchored ordinary body producer for all ranked control readers | `20261202T114317-faa25108a000` | 63,892 |
| Original local/Main body agreement and complete selected-body agreement | `20261202T114421-32b56b229c61` | 99,222 |
| Fixed Main header-site inventory and actual pre-write bounds | `20261202T115223-c58908aad446` | 99,031 |
| Single/packed header String-bound endpoint conveniences | `20261202T115400-3e5362e21f4c` | 99,016 |
| Integer calls, complete compressed groups, mixed grouping and reached-reader unfolding | `20261202T115517-2184599ba8c0` | 50,910 |

These are focused worker results queued for delivery integration. The actual
header-site inventory fixes the parser state, following cursor and declaration
row before runtime arguments, and replays every row against its pre-write actual
and modeled store. It retains dynamic String origins and shifted null bounds.
Nested call payload sites and body String bounds still require their explicit
connections. Package, local and Main body agreement are now proved in their worker
branches; their combined integration and the authoritative single/packed
current-tool endpoints are still being joined.
The relational external-tool model's remaining reading-agreement condition is
a proof obligation, not a new trusted external assumption.

The full Integer group proof preserves failure, cursor, bounds, operand count,
staticness and read effects. A first call-proof attempt hit Lean's deterministic
200,000-heartbeat elaboration limit during implicit argument synthesis. Naming
the context, selected bodies, parsed result, count and inferred bound made the
same theorem pass at the default limit; no memory or heartbeat setting changed.
The remaining physical Integer join covers non-call atoms with interval-valued
cells, recursive indices and the joint Integer/Boolean actual-reader recursion.
It is not supplied by the old singleton-only atom theorem.

The delivery source-facade batch `20261202T094017-fcd635900b77` remains frozen
on its original proof inputs. It has now built the declaration candidate in
2,820 seconds and is checking the contract candidate; its terminal audit is
pending. The complete native run `20261202T034213-27109db2e7a1` also continues
on the unchanged sources, four workers, 60-second / 1,000 MiB policy. At 11:55,
its 80 finalized reports contained 14,562 proof and 1,366 flow entries, all
severity `info`, with no unresolved resource-limit site in those reports.
Output_Profile's final report and terminal accounting remain pending. The
owner's authorized 4,000 MiB comparison has not been needed or performed.

The [12:00 affinity observation](resources-1200-dec2.json) found every one of
62 observed native/Lean threads inside guest CPUs 0–7, with no exception.
The host's effective affinity reports exactly eight CPUs. About 52 GiB was
available at the nearby memory observation; these are snapshots, not peaks.
Existing proof subthreads retain their recorded Astra Max selection; live lead
settings and total team cost remain unavailable. Final integration, complete
assurance, regressions/Rosetta reconciliation and independent delivery review
are outstanding. PR #466 remains draft and requires separate merge permission.


## Non-call Integer atoms and nested actual bounds — December 2, 12:27 UTC

The [continuation index](resumed-1230-dec2-run-index.json) retains 23 terminal
attempts after the previous snapshot: seven successes and 16 failed development
attempts. All 53 indexed artifacts match their retained hashes and producer
bytes. Active audits are excluded. These are focused checks, not a completed
combined or whole-project checkpoint.

| Focused result | Run | Audited declarations |
| --- | --- | --- |
| Full Integer flat expressions and strict-suffix actual substitution | `20261202T120030-142ff838113c` | 51,167 |
| Original nested call payload readings | `20261202T120034-1d178bef97f8` | 43,941 |
| Header payload source/table recovery | `20261202T120321-d9e3add702fc` | 43,953 |
| Scalar and interval-valued indexed atom equations | `20261202T121049-18300c48586a` | 35,197 |
| Both operand bounds in reached initializer call arguments | `20261202T121432-1145bdf484e0` | 93,950 |
| Actual nested arguments before each selected Main declaration write | `20261202T121653-6800b14bae8a` | 99,052 |
| Complete non-call Integer atom dispatch at the original active frame | `20261202T121935-7a4d61cef375` | 35,221 |

`IntegerNative.noncall_projection` covers literals, scalars, attributes and
interval-valued array cells with their complete read effects. The Integer flat
expression theorem still requires the atom correspondence premise to be joined
with calls and the paired physical Integer/Boolean recursion. The selected
header-bound theorem now includes nested actuals for both Main forms; executable
body String bounds and final single/packed source/tool endpoints remain open.
The packed endpoint attempt `20261202T121347-15dc1a9ca3d1` built the localized
Condition step but failed before its audit on a theorem-binder syntax error.
It remains failed and is not counted as a passing Step audit.

Validated worker changes through `234a3ebaf8` and `c52ff15cde` are integrated in
an isolated checkout at `372963fa7b`, with combined checking still pending.
The delivery source-facade batch continues on frozen inputs. Its contract source
candidate was actively computing at the 12:27 observation; the complete native
run was advancing through `Function_Locals`. Neither has a terminal success.
The native policy remains 60 seconds / 1,000 MiB; no 4,000 MiB experiment was
needed or performed. The [affinity observation](resources-1230-dec2.json) found
all 72 observed native/Lean threads within guest CPUs 0–7, without exceptions.
The memory figures are instantaneous observations, not a measured peak.

A setup-help query unexpectedly invoked the native bootstrap, whose resolved
versions remained GNAT/GNATprove 16.1 and GPRbuild 26.0. The following Lean
bootstrap download was stopped before installation; the running Lean tool was
not replaced. No governed source/proof/tooling input changed. Final managed
input/tool checks still apply; this maintenance action supplies no validation.

Existing proof subthreads retain their recorded Astra Max selection. Live lead
settings and total team cost are unavailable. Complete assurance, regression
and Rosetta reconciliation, and independent delivery review remain required.
PR #466 stays draft; merge requires the owner's separate instruction.


## Physical reader composition and current tool endpoints — December 2, 12:57 UTC

The [continuation index](resumed-1256-dec2-run-index.json) retains 31 terminal
attempts after 12:20: 13 successes (12 Lean audits and one workspace preparation),
17 failed development checks and one deliberately interrupted integration check.
All 77 indexed run and cache-transfer artifacts match their recorded hashes and
the producer bytes. Active audits are excluded; failed and interrupted runs
remain labelled as such.

| Focused result | Run | Audited declarations |
| --- | --- | --- |
| Localized Condition step and strictly later Integer-call actuals | `20261202T122530-131f54e0369f` | 77,833 |
| Packed ordered inventory, reading agreement and relational tools | `20261202T122705-d64008329391` | 117,817 |
| Original single-file selection, checks and process observations | `20261202T123131-ad627f358aa3` | 181,059 |
| Plain-source null/output tool contract and its mathematical model | `20261202T123851-fad161298217` | 183,594 |
| Physical Integer step with actual scalar/Boolean callbacks | `20261202T123915-7709cf400306` | 78,191 |
| Physical Condition step | `20261202T124106-e47212fcf0c3` | 78,106 |
| Joint Integer/Boolean recursion from the remaining relation adapter | `20261202T124356-4ae925ff0354` | 78,213 |
| Original packed specification and selected source/tool context | `20261202T124748-1748eb428335` | 198,876 |
| Both native leading-sign settings in the physical Integer reader | `20261202T124935-7ca47924e9d3` | 78,214 |
| Actual executable String operand bounds and nested calls | `20261202T125155-94275d203e2b` | 96,122 |
| Scalar/Character/String physical branch connections | `20261202T125301-48ad215b1c85` | 77,974 |
| Executable String assignment bounds | `20261202T125531-b410db10b4d8` | 96,132 |

The physical reader induction covers all array-read modes and valid active
flows, including arbitrary bounded initializer intervals. Integer at the current
cursor uses actual arguments strictly later in the source; Condition can then
use Integer at the same cursor. Its remaining adapter is being assembled from
the checked scalar and text branch lemmas. Those lemmas retain complete result
records and read effects, derive reference cursor bounds from the original
grammar, and use the native String step/return contracts over their full domain.
No equality of the desired complete reader answer is added as a trusted premise.
The root's early helper attempts failed on Lean keyword, let-normalization,
simplifier and lint issues; the repaired helpers passed at default limits.
These were not native solver timeout or memory-limit failures.

The single-file tool interface uses the original plain source, with separate
null and selected Output_Profile routes; it does not fabricate a package Bundle.
The packed source theorem still uses the interpreted wrapper callees. Direct
native wrapper-call/alias equality, executable control-site String bounds, and
the final authoritative facade/root migration are still in progress. These
focused successes therefore do not establish the final combined endpoint yet.

The isolated integration workspace retains two independently copied cache seeds
under [integration-cache-20261202](integration-cache-20261202/): the packed-tool
run's 1,557 eligible module families (24,904 files) and the single-source/tool
run's 1,306 eligible families (20,888 files). These counts overlap. Each installer
checked the tool and transitive source identities and preserved object sidecars
and Lake metadata; normal dependency checks and fresh audits remain required.
The first broad integration run `20261202T123551-0a4e217c3849` was interrupted
when it began recomputing expensive source certificates absent from the packed
seed. Its completed work remains cached. An initial Main-seed install was
rejected by the existing live-workspace guard before publishing any artifacts;
the later installation succeeded with the target idle. A new combined audit
runs on integration commit `1b3e37eec6`; no terminal success is claimed here.

The frozen delivery source run has passed `ComposeContractSourceCandidate`
(3,329 seconds) and `ComposeArrayTypeSourceCandidate` (355 seconds) and continues
through its downstream targets. The complete native run is still active; its
80 finalized reports contain 14,562 proof and 1,366 flow entries, all `info`.
The final Output_Profile report remains outstanding. CPU allocation stays within
0–7 and native solver limits remain 60 seconds / 1,000 MiB. No 4,000 MiB trial
or limit increase has been performed. Proof subthreads retain Astra Max selection;
live lead settings and total cost are unavailable. Complete assurance, final
regression/Rosetta reconciliation and independent delivery review remain open.

## Combined endpoint checkpoint and regression launch — December 2, 13:21 UTC

The [continuation index](resumed-1320-dec2-run-index.json) retains 19 terminal
attempts: nine passing Lean audits, one successful native workspace preparation,
and nine failed development checks. Its 46 indexed artifacts match their
recorded hashes and producer files. Active runs are excluded. Failures remain
failed; the successful checks do not relabel earlier attempts.

Combined run `20261202T125544-73763f2be5a8` passed on integration `1b3e37eec6`
with the two recorded, uncommitted language/catalogue wording corrections.
Its seven targets built in 1,751 Lake jobs (1,205.561 seconds), followed by a
fresh audit of 206,734 declarations (8.323 seconds). It reused the documented
cache seeds and completed source objects; it was neither a clean build nor a
kernel replay. The newer focused physical-reader, native packed-wrapper and
executable String-site commits were integrated afterward, through `895137be08`.
Those newer inputs still require their final combined checkpoint.

`20261202T125912-12122ef60305` proves the physical Integer/Boolean readers and
function-input reader from the native body equations and return contracts.
The earlier remaining `RelationsFromIntegers` premise is now derived. Selecting
that family from the authoritative source and consuming it at both Main forms
remains work. `20261202T130401-d29b6314963f` connects native packed acceptance
to the current tool endpoint, with its reader import boundary still explicit.
The String assignment, guard, loop and procedure-input site checks pass;
`20261202T131856-6b1d31e2156d` additionally passes executable block composition.
Main endpoint exports, complete callee-body/return coverage, and facade migration
remain required. No token-only source conjunction substitutes for those joins.

An isolated regression checkout copied the native tool installation and reran
bootstrap in `20261202T131540-9dff8307bc99`. The donor installation was not
modified; generated installation paths were rebuilt for the recipient. The
[setup log](regression-20261202/regression-preparation.log.gz) records GNAT and
GNATprove 16.1 and GPRbuild package 26.0.1. Build
`20261202T131644-8635f51cc682` passed. Managed emitter/discovery run
`20261202T131828-c807befcf651` regenerated the catalogue from that binary and
found [873 distinct test identities](regression-20261202/regression-test-identities.txt.gz),
also distinct after normalizing the optional `tests.` prefix. The only discovery
cleanup changes the shared-bindings class import to a module import, removing
nine duplicate executions. All nine operator-advisory specializations remain.
The corrected catalogue and test import are committed as `c83b6e99b4` in the
regression checkout and `82c2977db9` in integration.

The complete suite `20261202T131914-f4affa55c834` is active on CPU 5 against
the frozen regression snapshot, with a 16 MiB Linux soft stack limit. Its
proof-reading tests will need applicability review against the final proof
assembly. The native audit on CPUs 0–3 and delivery source audit on CPU 6
remain active. At the [13:12 observation](resources-1315-dec2.json), all 65
observed proof/tool threads stayed within guest CPUs 0–7; approximately 48 GiB
was available. This is an instantaneous memory observation, not a measured
aggregate peak. Solver policy remains 60 seconds / 1,000 MiB; no larger-memory
trial was needed.

Existing proof subthreads retain their recorded Astra Max selection. Runtime
lead settings and whole-team cost remain unavailable. Complete assurance,
final regression/Rosetta reconciliation and independent delivery review remain
outstanding; PR #466 remains draft and unmerged.


## Packed execution bounds and source-policy repairs — December 2, 14:12 UTC

Worker `2abb3bf8a9`, integrated as `de2bb77411`, connects packed Main's
reached String bounds and package Integer/Boolean/expression-body operands to
the selected native tool execution. Focused run `20261202T140031-7e2ffacbf3b5`
passed 1,757 build jobs and a fresh 203,739-declaration audit with the normal
three foundations. The failed and interrupted preceding attempts remain in the
packet. Main local-routine bounds and final single/packed facade assembly remain
in progress; this is not complete-program acceptance.

The frozen full regression run exposed stale checked-in source certificates,
an obsolete test referring to the removed ProcedureNameSourceCandidate, and
an unwanted authoritative-source dependency in ComposeSourceCandidate. Integration
commit `59545f7dee` moves the exact bound-reader token declarations into a small
source-only module and moves the exact `array_parameter_imports` theorem to the
existing function source bridge. No statement, domain or proof body was changed.
The procedure test now checks the current writable-identity and sibling-effect
source checks against the actual Output_Profile body. An independent read-only
review confirmed the moved blocks byte-identical and the candidate's 882-module
closure free of source certificates, `include_str`, and the forbidden bridges.
The 916-module authoritative-check closure retains its full source bridge.

Commit `e3bc215b86` synchronizes eleven checked-in generated certificates with
the current managed proof workspace. The complete source-policy class passed
all 16 tests in `20261202T140635-b75e53a5003e`, including independent regeneration
parity. Focused Lean run `20261202T140706-0728b7e73100` checked both moved-definition
consumers and freshly audited 72,130 declarations. The affected expensive source
candidates still require final validation. Two preceding custom-tool attempts
(`20261202T140515-d90e528f80ec`, `20261202T140553-b7ec59e7c39f`) failed in preflight
because the integration checkout deliberately has only Lean installed; no test
or solver ran in either. Their automatic workspace snapshots copied historical
repository reports; the redundant copies are omitted from this delivery packet.
The original ledger snapshots and earlier evidence packets are unchanged. The
successful check used the managed test entry point.

The 09:40 frozen source batch has since reported failed Boolean/Character source
comparisons and a recursion-depth failure in ComposeHelperSourceCandidate.
Its other targets are still running. Preserve its completed objects and terminal
failure status; diagnose the exact source/semantic differences before retrying
that candidate. The complete native audit remains active on CPUs 0–3. All 18
original native failing sites already passed complete-helper checks at unchanged
60-second/1,000 MiB limits. The Main subthread's separate 200,000-heartbeat
elaboration problem was resolved by explicit formal/cursor arguments; neither
that failure nor the current source-comparison failure establishes a solver OOM.

Claude Fable 5.2 Max is independently reviewing the physical source-library
constructor at `7baa9fd2ad`; activation and observed model are checked by the
launcher. The review is still active, not an acceptance result. The
[14:11 resource sample](resources-1413-dec2.json) records eight detected CPUs,
all 31 observed proof/tool threads confined within guest CPUs 0–7, no affinity
exception, and approximately 49.65 GiB available RAM. This is an instantaneous
observation, not a measured peak. Lean worker/thread settings remain bounded by
the reserved CPU set; runtime support threads also inherit that affinity.

The complete regression, native audit, final combined Lean/module/source audit,
Rosetta reconciliation and independent delivery review remain outstanding.
The active regression's failures are not relabelled as success by the focused
repair checks. No solver-memory experiment, feature completion or merge is claimed.


## Physical-library review and callee checkpoint — December 2, 14:24 UTC

The [Fable 5.2 Max physical-library review](../../reviews/review-scalar-physical-library-20261202/README.md)
finished successfully after 1,862.8 seconds. It confirms the shared-worker
induction is a derivation, but finds omitted Ada type facts in two premise
domains, making the source/typed-result requirements inconsistent on values
that Ada cannot represent. F1 is accepted as a delivery blocker: restore native
flow/count bounds even on default frames and require actual library metadata
typing. Prove the two affected return facts and carry the native facts through
single/packed consumers. The response retains every finding and distinguishes
the required domain/claim corrections from the optional corroborating witness.
This does not alter admitted Silver inputs, runtime code or solver limits.

Local-callee work `d61ba7040b` and `207b40d991` is integrated as `9195ff9f62`
and `e28273d844`. Run `20261202T141504-53af8fe30a76` passed 1,351 build jobs
and audited 1,335 modules / 183,865 declarations. It covers the concrete local
declaration order and all callee operands/branches/loops/returns, with the single
tool observation tied to precisely the same initialized stores and runtime.
Package-default adapter `4b606f2788` (integration `6524fab53d`) passed
`20261202T141139-09bed8d47d6b`, 203,135 declarations. These checks predate F1's
central validity changes; affected consumers must be rechecked after the repair.

The native run has progressed from Application_Statement to Application_Tail;
its final Output_Profile report and terminal audit are still pending. The full
regression and independent remaining targets of the frozen source batch continue.
All failed source comparisons and earlier focused attempts retain their status.
No feature completion or merge is claimed.


## Type-domain and declaration-part repair checks — December 2, 14:39 UTC

The [review response checkpoint](../../reviews/review-scalar-physical-library-20261202/README.md#focused-repair-checkpoint--1439-utc)
records passing F1 domain/typed-return lemmas and F3 direct-callee gates, plus
the new initializer-array containment/capture leaf. Consumer propagation,
the concrete admission test and complete source/endpoint assembly remain open.

Root `6f01222f83` replaces the old Boolean source facade with the existing
current catalogue-aware signature/body, keeping typed-tree precedence/scope and
`NativeBoolean.run_eq`'s explicit argument/cell interpretation. It checks Boolean,
Character and guarded declarations first on existing reviewed source parts, then
requires unique complete-file extraction equalities before the authoritative
source transport. Focused run `20261202T143303-fa37d1651e2c` passed and audited
65,361 declarations. The preceding `20261202T142858-82e1f493ec42` failed only
because extra simplifier arguments were unused; those arguments were removed.
The original multi-hour full-source attempt remains separate and unsuccessful
for its helper target. No whole-source success is inferred from the part check.

An independent read-only review confirmed the current Boolean body passes
`Catalog => Catalog`, its native contract requires catalogue validity, both
closed/current object interpreters consume `run_eq`, and no old conditional
Boolean model is promoted by the new syntax field. Character and guarded
statements retain their typed right-hand sides. Candidate/source separation
remains intact. Final full-file and complete assurance are still required.


## Native terminal and focused warning repair — December 2, 15:10 UTC

Complete native attempt `20261202T034213-27109db2e7a1` ended at 14:46:11 UTC
after 39,831.89 seconds with exit 1. Its 81 unit reports cover all 78 source
units and three generated units; all 22,326 checks (2,131 flow and 20,195 proof)
are discharged, with no unproved or justified check. This is still a **failed
run**, and the complete canonical audit did not execute: warnings-as-errors
rejected `variant-no-recursion` on the nonrecursive `Read_Counted_Bound`.

Worker `4a3f7fe82b` (integration `76137a5596`) removes only that redundant
Subprogram_Variant, preserving the existing runtime/Static postconditions,
No_Inline pragma and subsequent source line positions. The matching current
Counted source specification and reviewed tokens changed together; the generator
changed three output certificate files. No obligation or warning suppression,
runtime behavior change, domain narrowing or solver-budget increase is involved.
The final native source also includes the previously checked catalogue wording.

The first focused attempt `20261202T145727-bfa5f140860f` proved ten checks but
failed managed coverage selection: the body line 4657 is not the reported entity
location. The native `.spark` inventory locates the complete helper at its
forward declaration, line 4638, column 13; its existing No_Inline remains intact.
Corrected canonical focus `20261202T145928-d6f24d499822` passed in 33.14 seconds,
with precisely one fully analyzed helper and 2 flow + 8 proof checks. These
attempts retain their original outcomes and scope; other unit reports captured
with the focus are retained workspace context, not additional focused results.
Warm complete validation `20261202T150232-bff294c5404c` now runs on CPUs 0–3
at the unchanged 60-second/1,000 MiB policy. Final complete native success and
the fresh compiler build remain pending.

Array-argument containment propagation `90146c510a` (integration `072bed5596`)
passed `20261202T143947-6cbe4a9325ef`, auditing 75,280 declarations. Package
catalogue/local-initializer typing and the repaired physical-source consumer
passed `20261202T145703-de698e28e4fe`, 203,719 declarations. The subsequent
package installation and reader-declaration batch
`20261202T150250-2becd852ae91` passed 1,753 modules / 203,989 declarations;
its checked worker commits `64ab0ffe6d` and `2b7e2a3716` await integration.
These are focused results, not a complete final-token audit.

The continuing proof agents retain their recorded Astra Max selections; live
lead settings and total team cost are unavailable. The source facade review
also identified the need to preserve the existing explicit No_Inline token
check when replacing the obsolete counted-bound wrapper specification. That
review correction is required before final source validation. The old frozen
source batch and full regression still run independently; neither is a passing
complete assurance claim. The [15:06 resource sample](resources-1507-dec2.json)
finds eight detected CPUs, all observed proof/tool thread affinities inside 0–7,
no exceptions and about 46.26 GiB available RAM. This is a point observation,
not a peak-memory measurement.

## Native-flow and current-reader integration — December 2, 15:55 UTC

Integration commits `48b62cc703` and `ca52a6caa6` now carry the checked
package installations and reader declarations described above. Main's actual
declaration entry, stored-cell typing and installed-cell typing passed
`20261202T150738-dfd1527d5655` (94,546 declarations), integrated as
`259dd1511a`. The shared physical header-site argument passed
`20261202T151747-fe240c994bce` (76,982 declarations), integrated as
`ea870363d9`. The shared declaration walk, single-file initializer readers
and actual body entry passed `20261202T152213-650d1ec10490` (101,503
declarations), integrated as `0a653e75b0`.

Counted-wrapper source focus `20261202T150612-456b8fa713fc` passed 49,952
declarations and retains the separate No_Inline source check. Scalar/String
forwarding source parts passed `20261202T152651-e982df8f4767`, auditing
46,415 declarations. These part checks still require complete-file transport.
The physical forwarding semantic attempt `20261202T153402-a6b8aedfd851`
failed during elaboration before its audit; its type and resulting equality
diagnostics are retained. It is not a solver-timeout or memory failure.

Root integration `8876055486` proves that every successful basic statement
preserves complete native scalar-flow validity. Scalar assignment derives its
endpoint bounds and declared-range containment from the valid environment and
accepted native guards; other statement arms preserve the cells or change only
the path. Focused run `20261202T155219-63f8125a869c` passed 724 build jobs
and audited 58,496 declarations. This leaf is an input to the remaining body
propagation; it does not introduce an extra program-endpoint premise.
An independent Astra Max read-only review of `8876055486` found no dropped
domain or state-preservation gap across the six statement constructors; the
separate `basic_domain` argument retains the cursor and path bounds.

The old frozen source batch has also exposed stale procedure-body and
procedure-prefix source interfaces. The current executable procedure-body model
already represents Local_Catalog and its forwarding through local initializers,
output prefixes and statement readers. The authoritative aggregate is being
updated to that model; the old conditional model must not be asserted equal to
current Ada. These repairs, body-flow propagation, full source transport and
complete combined Lean validation remain unfinished.

Integration seeded 562 source-matched module families (8,992 files) from Main's
immutable donor for `20261202T152213-650d1ec10490`. The donor manifest SHA-256
is `36812d8e2ced7041e4a7644c762a7250c0c6daedffca8d8d55f137b55273105b`;
the local transfer record is
`tmp/integrated-endpoints-444-dec2/tmp/single-verified-cache-20261202T152213-650d1ec10490.json`,
relative to the primary checkout. Source closures, tools and copied files were
compared before installation; the Basic flow run then performed its own audit.
This describes cache reuse, not a clean replay.

During this checkpoint the observed proof, compiler and solver threads were all confined
to guest CPUs 0–7, with no affinity exception. Native uses 0–3, package Lean 4,
regressions 5, the frozen source batch 6, and focused Main/root checks share 7
sequentially. Native limits remain 60 seconds / 1,000 MiB. Complete native
refresh and the original regression remain active; the regression is compiling
the existing 64-part dynamic-expression boundary under its three-hour timeout.
The final test census has 874 distinct identities, including the still-pending
nominal-array initializer regression. No complete delivery or merge is claimed.

## Loop and packed-execution follow-through — December 2, 16:14 UTC

The physical scalar forwarding proof now passes: worker `59eb44e953`
(integration `ded4826498`) binds every scalar-flow wrapper argument, the
complete returned result and both relation operand positions. The omitted
Allow_Sign actual is tied to its checked native default. Run
`20261202T160046-bd84b9df151c` audited 84,289 declarations. The preceding
`153402-a6b8aedfd851` and `155638-6886419bfc89` attempts retain their failed
type/universe diagnostics; neither failure was a resource-limit outcome.

The current high-level procedure source interface passed
`20261202T155918-6ad3b4243826`, 44,989 declarations. Integration
`5b971937be` connects the authoritative aggregate to the existing current
catalogue-aware executable body, preserves the outer declaration's scope and
precedence checks and the metadata-append contract, and leaves legacy model
statements conditional. The changed complete-file selector and final aggregate
still require validation; interface success does not establish that transport.

Loop context and flow preservation passed `20261202T160602-4411132fb801`
(50,401 declarations), followed by its bounds/binder extension in
`20261202T161154-e0cc91dc535a` (50,402). Integration commits `f18bcc2355`
and `8658bff8f7` derive the appended immutable binder from actual name/capacity
guards and typed endpoints, retain empty-range coverage, and prove the native
flow through entry and exit. Array/Range bounds come from metadata; counted
operand-return facts are required only on the selected counted branch. Main's
physical-reader integration must still discharge those facts. An independent
Astra Max static review found no dropped domain or field. The first attempt
`160502-d4120b22245d` failed for a missing imported abbreviation and an implicit
context index, both repaired before the successful checks.

Package expression/object sites passed `20261202T155610-9f93ccd91fc5`
(202,255 declarations), integrated as `ea9b775c33`. Packed Main header/body
entry, package expression rows and ordinary local declaration dispatch passed
`20261202T160310-70cae2f4ce59` (202,422), integrated as `c6a56af9ec`.
The package ObjectCalls draft had hit the 200,000-heartbeat elaboration limit
while normalizing unresolved record casts. Explicit frame and catalogue-field
equalities, keeping the recursive call record opaque, removed the problem;
that module compiled in 2.3 seconds at the unchanged limit. This was a Lean
elaboration issue, not native solver memory exhaustion.

The same reader properties are now indexed by the selected physical library
and returned from the public packed `SourceLibraries.execution` theorem
(integration `d46a0c4f8f`). Its focused run
`20261202T160608-9e8b9a598b62` audited 1,765 modules / 204,091 declarations.
Every accepted candidate keeps its own reading; these properties are
conclusions rather than added program premises. Ordinary and application
recursive flow propagation, output/return sites, current prefix-source checks
and full final source assurance remain in progress. Complete native refresh
and the original regression are still active. The 16:12 point observation
reported 62 GiB total RAM and 48 GiB available, without swap; it is not a peak
measurement. No solver-limit change or feature completion is claimed.

## Package output readers — December 2, 16:27 UTC

Run `20261202T161534-f874eafee876` passed the focused package output-reader
target and a fresh audit of 120,593 declarations. Worker commit `a01d615af0`
is integrated as `3a1b39499d`. Each output-prefix row now derives the physical
input read at the actual formal and assignment cursor, with ordinary input
mode and empty initializer values. The completion-reader proof establishes
the native context with its reset declaration count. These are local reader
facts; the ordinary and application recursive execution joins and final
complete-source validation remain in progress.

At 16:27 UTC, every observed thread of the active Lean, GNATprove, build and
solver processes had affinity within guest CPUs 0–7. The native audit used
CPUs 0–3, regression CPU 5 and the frozen source batch CPU 6; the focused
proof workers coordinate CPUs 4 and 7 through managed reservations. No affinity
exception was observed. The native refresh and full regression have not yet
reported terminal outcomes. The earlier native run remains failed despite
discharging its checks, because its redundant-variant warning failed policy.

## Current-source validation replaces obsolete batch — December 2, 16:30 UTC

The lead interrupted `20261202T094017-fcd635900b77` at 16:28:34 UTC after
24,487.35 seconds. It had already reported five source-module failures. An
independent Astra Max dependency review established that all six requested
targets differed from current integration `3a1b39499d` in their transitive
source inputs. The active `PredicateScalarBodyCandidate` also depended on
the older complete Output_Profile token sequence, before the redundant native
variant was removed. Continuing could warm some unchanged dependency objects,
but could not yield a current-target audit. The managed terminal is
**interrupted**; neither the partial builds nor this resource decision changes
the reported source failures into successes.

The isolated process group received SIGINT; the runner, Lake and current Lean
child all exited. Completed objects and the original managed diagnostics remain
available, and the terminal event/log are retained in this packet. The native
audit and regression were left running. Delivery merge `db9400f811` combines
the checked integration repairs with the independently accumulated evidence;
the three documentation conflicts were resolved by retaining the newer appended
records and taking the union of artifact entries, whose shared keys agreed.

The current `Silver.ProcedureDeclarationHighSourceChecks` target now uses CPU 6
on that combined source snapshot. Its governed files were already in their
final merged state at launch; only the documentation conflict resolution and
merge commit followed. This is a focused actual-source check, not the remaining
complete Lean checkpoint or a feature-completion claim.

## Closed routine and recursive worker domains — December 2, 16:42 UTC

The physical routine packet `4402ba8ef1` (integration `d41ce5ba86`) passed
`20261202T162736-90c2d9dd6cd3`, with 103,395 audited declarations. It derives
the actual counted-loop operand bounds, explicit writable-argument updates,
package reset flow, expression-function result workers and marked source-trace
erasure. The ordinary recursive traversal `60611010c5` (integration
`7d23763ffe`) then passed `20261202T163837-ba3cdfd083b1`, with 103,424
declarations. Its sequence, guard and loop cases retain the selected source
nodes and return native flow validity. The preceding focused attempt
`163702-a707b13c3e8e` remains failed.

Integration `2507bc309c` derives both closed-function and closed-procedure
statement frames from their existing source carriers. It retains local rows,
the complete formal window, the actual begin token and all initialized output
rows, then establishes all native context and initial-flow conditions. The
public results add no native-validity premise to `LocalAt` or `ProcedureAt`.
The first attempt `20261202T163348-d3da374cba5f` failed on a missing helper name
and three projection/normalization proof steps; the repaired
`20261202T164025-2e5bc0d36c12` passed 86,482 declarations. An independent Astra
Max static review found no narrowed domain or omitted source field. These
failures were elaboration diagnostics, not native solver exhaustion.

Package installation commit `9a0c359cf0` (integration `71e535c4bc`) passed
`20261202T163233-d3d5a045f787`, auditing 1,767 modules / 204,109 declarations.
The selected packed readings retain each output initializer's physical input
before append and the valid body context after append. Application recursive
flow/worker propagation and final tool attachment remain unfinished.

The procedure-prefix model now distinguishes the fixed read frame from the
evolving output frame even when their procedure metadata differs. Run
`20261202T162917-249e31736d7a` passed the current helper interface and four
source selections on the checked source part, auditing 47,548 declarations.
The implementation is `09d1d8d09f` (integration `dd1c647c9f`). Earlier attempts
`160942-4b2da89f1127`, `161822-039eb61cb313` and `162308-1375e2c00ac5`
retain their failed proof/elaboration diagnostics. The complete-file facade
`006d9b4396` (integration `957b83e40e`), physical source assembly `daa9ea99af`
(integration `a7c569f59b`) and aggregate type update `6e7a6c8875` still require
their shared current-source validation. The actual physical execution and
native-contract interpretation boundary is being checked separately; source
token equality alone is not claimed to establish those premises.

## Selected worker traces and continued validation — December 2, 17:10 UTC

Integration `e3c3cf29f2` includes the single-file selected worker readings and
the ranked application scanner. `20261202T164906-4f5b45b0dfba` passed 1,447
modules / 187,298 declarations; its header-routine follow-up
`20261202T165617-421198621014` passed 1,454 modules / 189,792 declarations.
The source reading retains the actual declaration cursors, local callees,
statement trace and terminal readers. The earlier failed attempts are retained
with their actual outcomes.

The application range/arm/body batch `20261202T165404-fd977bd01bac` passed
1,291 modules / 101,596 declarations, including loop entry and returned flow.
Its integration is `226837b38d`. The packed Main and installed-routine consumers
are still being checked. The first consumer attempt
`20261202T165610-d6bbcccabf91` failed on type/name/projection elaboration after
building a changed source dependency; its successors `170601-51ce3261d4c3` and
`170659-fb81791ba526` also remain recorded as failures. These are Lean proof
repairs, not native solver memory exhaustion.

An independent Astra Max static review confirmed that the single-file and
packed wrapper drafts preserve their selected reading, worker family and
existing tool contracts. It requires the name-shadowing/binder repair in the
final wrapper and the pending recursive packed statement/return aggregation
before endpoint acceptance. The compiler-wide physical execution and native
contract interpretation remain explicit; no unconditional raw-worker inhabitant
is claimed. This review is narrower than final delivery review.

The current complete native refresh `20261202T150232-bff294c5404c` remains
active. Its preceding full run discharged all checks but failed the redundant
variant warning; that failure is not promoted to a pass. A bounded inspection
of updated Why3 session files found failed individual attempts paired with a
valid solver result for the same goal, and no explicit timeout/out-of-memory
result in that inspected set. Warm sessions retain old attempts, so their
counts do not measure new failures. No unresolved native memory-limited goal
has justified the proposed 4,000 MiB comparison. Limits remain unchanged.

At 17:06:51 UTC the host detected eight CPUs and every one of 109 observed
proof/tool threads was within guest CPUs 0–7. Native used 0–3, regression 5,
current-source checking 6 and endpoint assembly 7; the package consumer lane
uses 4 when running. About 55 GiB was available out of 63 GiB, with no swap;
this is a point observation, not a peak measurement. The original regression
is past the maximum-expression case and continues through its final test
modules. Its known failed identities still need complete final reconciliation.

Current complete-file source validation, final endpoint specialization, complete
Lean/native outcomes, regression/Rosetta reconciliation and final independent
review remain required. PR #466 is draft and no merge readiness is claimed.

## Packed public execution and regression census — December 2, 17:27 UTC

The packed Main and installed-routine batch `20261202T170952-27005440ee9e`
passed 1,732 modules / 203,080 declarations. The public completion-chain follow-up
`20261202T171250-508022056434` passed 1,796 modules / 204,378 declarations.
Integration commits `2b57a5242d` and `3cdb60ea4d` retain these bodies, Main's
header-selected local callees and every selected function's terminal read in
`Program.Reading.PhysicalReads`, returned for the same reading by the tool
pipeline. The worker snapshot still contained the earlier redundant native
variant and matching `ScalarControlCounted` tokens; current-source combined
validation remains required. Its exported cache was correctly refused by the
current integration because those transitive inputs differ; no exception was
applied and no objects were imported from that packet.

The lead interrupted endpoint focus `20261202T170028-475086d2f42e` at
17:19:21 UTC after 1,126.048 seconds. Its generic dependencies had built, but
it had reached a duplicate `OutputBodyLines3` build already completed in the
delivery source run. Independent comparison matched generated source, normalized
setup, all 20 dependency facets and actual Lean/Lake binaries. The endpoint
wrapper also had known name-shadowing/binder repairs still to apply. Its terminal
status is interrupted; the isolated process group exited and completed objects
were preserved. The original source-validation run and native audit continued.
Integration `6d588e1e80` contains the repaired final wrapper, authoritative-source
specialization and root import, awaiting their focused/current-source check.

Both changed source chunks subsequently passed in the delivery run: Lines3
in 1,136 seconds and Lines6 in 994 seconds. The aggregate certificate remains
running. The local recursion-depth repair for the procedure-source assembly is
committed but not yet validated; the source run's earlier failure remains a
failure, regardless of its useful completed dependency objects.

The [independent regression reconciliation](../../reviews/review-scalar-regression-applicability-20261202.md#terminal-census-and-prepared-rosetta-follow-up--1723-utc)
accounts for all 873 original identities and the 874 final inventory. The
original full run finished failed with 869 successes and four failing identities.
Prepared Rosetta metadata passed its 12 tests; 16 source-policy methods and the
new nominal-array control remain to run on applicable final inputs. Complete
assurance and final delivery acceptance remain pending.

Claude Fable 5.2 Max began a read-only review of the assembled chain at
`6d588e1e80` in managed run `20261202T172548-96db0d071f81`, on guest CPU 5.
The launcher verified applied model/effort before submitting the prompt. Its
report is pending; no verdict is inferred from launch or intermediate reads.

The source-policy rerun `20261202T172932-b9accb98be13` passed all 16 methods
in 8.449 seconds on integration `6d588e1e80`, with one managed worker on CPU 4.
It covers the original four failing identities on current certificate/source
assembly bytes. The one new nominal-array admission control remains queued
with final compiler checks. Later proof changes still require applicability
review of the source-policy scan.


## Current-source reuse and endpoint review — December 2, 17:58 UTC

The delivery source run `20261202T162907-d164ba1693fd` finished failed on the
procedure-source assembly's option placement and consequent default heartbeat
limit. Its successful output-body certificate (705 seconds), source bridge
(151 seconds), Lines3/Lines6 and six procedure-source parts remain retained.
The corrected assembly directive is committed at `164d1964d7`, awaiting a
focused check. Fresh donor audit `20261202T173751-fc7a8fd3a6ee` passed
530 modules / 136,725 declarations in 26.7 seconds using three workers/threads.

The integration workspace imported 21 matching module families / 336 artifacts
from that audited delivery workspace, with zero unmatched modules. The transfer
manifest is `tmp/control-cache-aya023hw/manifest.json` relative to integration,
SHA-256 `fcc1b8d1f8a07d080b5cc623fe1320b92632fafd5f9e63a9e3b3784623869364`.
This is actual manual cache reuse; it is not a fresh certificate replay. Combined
source run `20261202T174031-61e5399f074e` uses integration `3ed8768f09`, three
workers/threads on CPUs 4, 6 and 7. It has the known assembly failure, but
independent current-source parts and the scalar flow wrapper have passed. Its
inputs remain frozen while useful independent work finishes.

Claude Fable 5.2 Max's assembled-endpoint review completed in
`20261202T172548-96db0d071f81`. The [verbatim report and separate response](../../reviews/review-scalar-endpoints-20261202/README.md)
retain its exact target, applied settings, limits and findings. It confirms that
the selected readings now retain complete control traces and callable inventories.
Its further callback-composition finding is required delivery work: sitewise
worker agreement has not yet been propagated through the enclosing acceptance
scanners. Two other repairs replace a direct primitive equality with the existing
source-derived theorem and restrict native interpretation premises to represented
mask/formal/watch values, deriving these facts at real callers. No claim-scoping
alternative or additional language restriction is adopted. The omitted earlier
review packet was already in delivery and is now linked beside this review.

Astra Max subthreads own scanner congruence, native primitive linking and native
representation-domain repairs, in separate worktrees. Sol High retained the
review packet. The live lead model/effort and whole-team cost are unavailable.
The native warm refresh continues on CPUs 0–3, with the final build queued;
no residual unresolved solver exhaustion has justified changing the 60-second /
1,000-MiB policy. Source-policy tests passed, and the final nominal-array test
remains pending. Complete native/Lean assurance, final regression/Rosetta
reconciliation and independent delivery review still gate completion.


### Procedure-source repair validated — 18:02 UTC

Focused run `20261202T175937-705196a642a4` passed
`Silver.ProcedureDeclarationHighSourceChecks` against delivery `47c24ac772`,
which includes fix `164d1964d7`. The assembly took 87 seconds, its authoritative
adapter 1.5 seconds, and the fresh audit accepted 136,727 declarations. Total
managed elapsed time was 124.979 seconds, using the automatic remaining one
worker/thread on guest CPU 5. Moving the options before the doc comment and
using the existing fragment reduction allowance repaired the elaboration; no
source-token equality or semantic statement was weakened.

The separate combined run still has its frozen earlier inputs and failed
assembly attempt. Its useful independent targets continue; after it terminates,
apply the validated fix and reuse matching artifacts. This focused success does
not change that run's outcome or complete the pending review repairs/audit.
The now-idle delivery cache is the declared seed for the isolated repair
workspaces, with all Lean sidecars and Lake metadata preserved. Each recipient
must let the normal runner synchronize its changed sources and check dependency
hashes; no recipient success is inferred from the copy.


### Review repair leaves — 18:18 UTC

The [response checkpoint](../../reviews/review-scalar-endpoints-20261202/README.md#focused-repair-progress--1818-utc)
records passing primitive source-import and native representation/default-frame
lemmas, their exact run scopes, failed attempts and pending consumers. The narrow
primitive repair is integrated at `e627c53363`; it supplies only the checked
lexical/scalar imports needed by the five helper operations. No broad legacy
parser equation package is assumed. Scanner callback congruence remains under
implementation, split between statement/control and declaration/initializer
proof owners; all proof owners retain selected Astra Max settings.

The original native refresh and combined source run remain active on unchanged
inputs. After the latter ends, the validated procedure assembly fix and new
review repairs still need a current combined check. The three new proof
workspaces copied the idle delivery cache after `175937-705196a642a4`, preserving
sidecars and Lake metadata; subsequent cache selection and fresh audits retain
their own inputs. Copying a cache alone establishes no new validation result.

### Review repair continuation — December 2, 18:46 UTC

The narrowed primitive-import leaf at `f9952e110e` passed managed run
`20261202T183715-77e70faa257e`: 11 seconds building and 6.691 seconds for a
fresh audit of 37,949 declarations, with one automatic worker/thread on CPU 5.
Its [independent premise review](../../reviews/review-scalar-primitive-imports-20261202.md)
and subsequent validation have distinct scopes. The physical-library and
authoritative-source consumers still need the combined recheck.

The scanner-operand module compiled in `20261202T181711-cdfe66d12204`, and
the scalar-assignment/output caller module compiled in
`20261202T183819-b383e691812e`. Both **managed runs failed** in downstream
targets before their fresh audits; those individual builds are not successful
focused checkpoints. The intervening `20261202T183131-c62debd13514` also
failed. The retained logs identify interval-cell conversion, dependent result
reductions and missing section/type arguments. These are Lean elaboration
repairs, not observed memory exhaustion or solver timeout. Statement/control
and declaration owners continue separately, sharing CPU 5 with the native
representation consumer checks. The declaration check is still active.

The frozen current-source batch `20261202T174031-61e5399f074e` continues on
CPUs 4, 6 and 7; its earlier procedure-source failure remains recorded despite
the separately validated repair. Native refresh
`20261202T150232-bff294c5404c` remains active on CPUs 0–3. A live `/proc`
inspection at 18:44:17 UTC examined 75 threads of Lean, Lake and native proof
tools: every affinity mask was within its assigned CPUs, with no exception to
0–7. Detection reported eight CPUs and MemAvailable was 53,196,648 KiB. This
is a point observation, not a continuous peak measurement. Solver limits are
unchanged. Complete native/Lean assurance, scanner acceptance composition,
final affected tests/Rosetta reconciliation and independent delivery review
remain outstanding. PR #466 is still draft.

### Native-domain callers — December 2, 19:08 UTC

The [caller checkpoint](../../reviews/review-scalar-endpoints-20261202/README.md#native-domain-caller-checkpoint--1908-utc)
records the four passing nonpacked targets, their integrated source identity,
fresh 103,531-declaration audit, and still-pending packed consumers. Its run
`20261202T185431-7c0a3be5494c` and the two failed declaration attempts
`20261202T184125-6bcd5e2f54ac` / `20261202T190517-cfb89084b9b6` are retained
below the ordinary `runs/` directory with original outcomes. Native refresh
and current-source validation continue on their existing frozen inputs.

### Statement caller checkpoint — December 2, 19:35 UTC

The [review response](../../reviews/review-scalar-endpoints-20261202/README.md#statement-returns-and-form-replay--1935-utc)
records the successful five-target scanner leaf check
`20261202T193311-6e92ce718903`, its fresh 101,170-declaration audit and exact
delivery-input comparison. Both preceding failed attempts
`20261202T191649-b6155fad0ab1` and `20261202T192057-cf5405c47aa2` retain
their original logs and outcomes in this packet. The whole declaration/body
scanner and public single/packed connections remain unfinished.

In the frozen source batch `20261202T174031-61e5399f074e`,
`PredicateNativeHelpersCandidate` reported that its nested
`CheckedBoundsGuard` proposition had no synthesized decidable instance. Repair
`81f84956cd` explicitly proves that guard's header/body conjunction. It also
names all nine `FlowSourceBridge.Checked` fields in the related flow candidate,
correcting the positional assembly after the bounds field was added. Source
tokens, expected bodies and semantic statements are unchanged. These two
assembly repairs still require Lean validation after the productive source
batch releases its workspace; its earlier failures remain failures.

### Eager-call and consumer audits — December 2, 19:46 UTC

The [next response checkpoint](../../reviews/review-scalar-endpoints-20261202/README.md#eager-scalar-call-and-scanner-consumers--1946-utc)
records the eager initializer and four scanner-consumer successes, their
captured-input comparisons and remaining concrete callbacks. This packet
retains `20261202T194015-e83eb7c6ae96` and
`20261202T194519-acb3a0cd5753` with their successful audits, and their failed
predecessors `20261202T193611-69d61c05750c` and
`20261202T193724-8b8fd218b946` without relabeling.

Independent static review of source-assembly repair `81f84956cd` confirmed
the exact NativeHelpers blob `ce412d5b541f4586a036efd9d428d1f322683f5e`
and Flow blob `90bf6fea1792790d7917f484306fecb414f3a1c4`. It checks the
Reads_Flow_Bounds header/body pair and all nine Flow fields; the Joined token
witness is byte-identical. The reviewer ran no proof or test. Validation of
these two repairs remains pending while the existing source batch completes.

### Outer and declaration checkpoint — December 2, 20:22 UTC

The [response checkpoint](../../reviews/review-scalar-endpoints-20261202/README.md#outer-wrapper-and-declaration-replay--2022-utc)
records the next three successful audits and their exact input applicability,
including the one changed import in the declaration run. Original failed
attempts remain failed in the retained ledger/log artifacts.

The root outer-helper workspace copied the **idle** delivery proof workspace
before `195038-ae2af82ba47a`, preserving Lake metadata and private/server
sidecars; it reused the sibling's pinned tools. That seed had last been used
by `183715-77e70faa257e`, after the earlier `175937` source checkpoint. It
contained less of the now-current package closure than the scanner workspace,
so the root focus rebuilt ordinary dependencies. A read-only cache comparison
found only 1,056 of the 1,255 composition imports covered by the scanner's
retained `194519` audit; no additional transfer or interruption followed.
The first root failure, subsequent unchanged-limit repair and fresh successful
`201709` audit are recorded separately. This is disclosed cache reuse, not
independent kernel replay or a successful first attempt.

### Complete scanner and declaration import checkpoint — December 2, 20:37 UTC

The [response checkpoint](../../reviews/review-scalar-endpoints-20261202/README.md#complete-scanner-and-narrower-declaration-imports--2037-utc)
records the successful `20261202T202851-e58073e2a630` and
`20261202T202931-f425c391a2fd` audits, current-input comparisons and
namespace-preserving catalogue extraction. Their seven success/failure run
records are retained here with their original outcomes. The declaration
scanner, concrete public callbacks, packed consumers and final combined
source/endpoint assurance remain pending.

The [20:44 single Main checkpoint](../../reviews/review-scalar-endpoints-20261202/README.md#single-main-statement-adapter--2044-utc)
adds the successful `20261202T203952-0b5fbb921fab` audit and the failed
`203122` / `204039` declaration attempts to this packet. Passing individual
modules in those failed batches is not reported as a successful focused audit.


### Packed physical domains and complete Main callbacks — December 2, 21:18 UTC

Delivery `6d9ae0f489` integrates worker `a5485a2115`: the packed object,
expression-header and routine callers derive formal-name representation facts
from the reached catalogue. Main uses the empty formal environment; routine
headers derive the facts from their actual metadata. The helper domains were
not narrowed. Run `20261202T204323-b8bb016905ac` passed 1,765 modules and the
203,481-declaration axiom audit on Linux, with one automatic worker/thread on
CPU 5: 1,440.786 seconds of build and 11.132 seconds of audit. All 1,742 captured
proof modules in the audited closure match delivery, with 23 regenerated
certificate modules outside that input-map comparison. This was a warm focused
check, without kernel replay. Its cache basis is the private idle donor copy
and the 67 source-matched audited families from `20261202T171250-508022056434`;
the manifest SHA-256 is
`7fcdaa4083d912ade3cd2e10b6f397252474ad64746aac35d27bf559bf2ff94b`.

Delivery `b92e208eaa` integrates worker `3f420612de`: both reached package Main
callbacks and the footer return now use the physical scanner. The equality
covers rejected body/footer outcomes after the original declaration guards;
it does not assume Main acceptance. Run `20261202T211315-aa6762a3ac1a` passed
1,402 modules and 105,298 declarations, with 11.726 seconds of build and 7.510
seconds of fresh audit, again one automatic worker/thread on CPU 5. All 1,389
captured audited proof modules match delivery; 13 modules are regenerated
certificates. The two exposed pre-existing header lemmas changed visibility
only. Failed intermediate declaration, package-completion and Main runs
`210758`, `210844`, `210959`, `211104` and `211219` are retained as failures.
Concrete declaration, PackageUnit and final endpoint integration remain open.

The frozen source run `20261202T174031-61e5399f074e` exposed 18 obsolete
assignment-source comparisons. Integer/Boolean scalar and array assignments
now pass Function_Catalog and carry effects, while that aggregate still
expected their older signatures or bodies. The repair uses the existing
current runtime ASTs and keeps target, ghost-model and complete native
contract checks; updating pins alone would be insufficient. Inspection also
found stale ordinary scanner signatures/bodies and an unconsumed
Boolean_Target_Component source check. Their current-source migration and
per-routine runtime witnesses are being focused in
`20261202T211431-6dbba039d9de`, in a separate frozen worktree. The retained older
predicate-model interpretation will be labelled as conditional and will not
be paired with current source checks as if it described the current compiler.
The ordinary loop/application statement source bridges and the reached native
Body_Tail contract connection remain explicit pending work. No complete
assurance or delivery claim is made by these focused results.

### Concrete declaration replay — December 2, 21:50 UTC

Delivery `602ee61dda` integrates worker `9a98250ae8`: both single-file
headers and the reached packed Main declaration path now replay through the
same physical scalar workers. The underlying scanner compares complete
returned state, including rejected declarations; its public adapters project
the native parser observation. Run `20261202T214040-04b0d835a3ec` passed the
two adapters and their 1,439-module closure: 14.761 seconds build, 12.010 seconds
fresh audit, 105,822 declarations, one worker/thread on guest CPU 5. This was
a warm Linux check with no independent kernel replay. The preceding failed
`213610` declaration and `213935` package-completion attempts remain failed
in the retained packet.

Of the audited closure, 1,425 captured proof files match delivery and 13 are
regenerated certificates. The remaining file,
`ScalarInitializerPackageMainAccepted.lean`, differs only because delivery
exports `declared_eq` and `entered_eq` (private-to-public); statements and
proofs are identical. The pending public-endpoint check includes that exact
visibility change, so this is not described as a byte-identical final closure.
Independent static review by the existing Astra Max domain subthread found
no blocking domain or circularity error: positive headers and the original
package history establish the declaration domains, without assuming Main
acceptance or the physical result being proved. This was a code review, not
an additional proof run. The packed Unit callback, public endpoints, current
source migration and complete combined audit remain outstanding.

### Public caller repair and resource handoff — December 2, 22:07 UTC

Package-completion retries `20261202T215227-ee26320762a0` and
`20261202T220307-e4c7354b50e9` remain failures. In the latter the complete
`ScalarWorkerPackageCompletion` module compiled at the original heartbeat
settings in 28 seconds; its enclosing Unit module reached its first elaboration
and still needs callback/record-reduction repairs. This is not a successful
combined focused audit.

Public run `20261202T215338-b22b70cd01eb` was interrupted at 22:02:46 UTC
after reporting two caller wiring errors. It also began an unexpected duplicate
source-certificate build: the estimate had counted existing objects without
checking their Lake dependency hashes. After confirming matching source, tool
and script inputs against successful idle delivery run
`20261202T175937-705196a642a4`, the scanner retained an immutable three-family
packet for OutputBodyLines3, OutputBodyLines6 and OutputBodyCertificate. Its
manifest SHA-256 is
`f18ff5ace6f2bd09e710d9d8efc434701fb0a3ae49d03962dcb47a2e84a72880`;
the 16 source dependencies match, and all 48 products (570,230,938 bytes) were
installed only after the recipient lease was free. The interrupted run is
retained as interrupted, and a repaired public check is separately pending in
`20261202T220523-22ea8d7df742`. No active workspace was used as a cache donor.

Root source run `20261202T211431-6dbba039d9de` was temporarily suspended
21:51:02–22:01:49 UTC while these dependent checks used CPU 5. Its 646.65-second
second suspension preserved process memory and proof progress; elapsed build
time therefore includes suspension. It resumed on CPU 3. At 22:01:22, the
existing native run was constrained in place to CPUs 0–2 and three effective
reserved workers, with every observed descendant/thread verified. Its original
`-j4` flag remains unchanged; affinity enforces the temporary three-CPU share.
The existing three-worker source batch remains on CPUs 4, 6 and 7, and the
public check has CPU 5. This uses the host's eight-CPU allocation without
restarting a native or assignment proof. The original launch records and
resource-adjustment events preserve both settings.

### Public endpoints and source-shaped runtimes — December 2, 22:29 UTC

The public single-file selector/endpoint and packed Main callback passed
`20261202T220523-22ea8d7df742`: 1,498 modules and 190,311 declarations.
Delivery `ff9d6821db` integrates worker `36a366d781`. All 1,474 captured
proof modules in that audit's closure match delivery; the other 24 are
regenerated certificates. This includes the declaration adapter's earlier
private-to-public exports. It remains a focused audit, without kernel replay.

Package completion and full Unit replay passed
`20261202T221224-df85760f807b`: 1,777 modules and 203,768 declarations,
16.236 seconds build and 10.444 seconds fresh audit. Delivery `8e8ac183da`
integrates worker `c1fed0ba1b`. The closure has 1,749 byte-matching captured
modules, 23 regenerated certificates, and five modules whose only subsequent
changes export existing private theorems: `ScalarInitializerClosedRoutineFrames`,
`ScalarInitializerMainPackage`, `ScalarInitializerMainPhysicalScan`,
`ScalarInitializerMainSingle` and `ScalarInitializerPackageMainAccepted`.
Statements and proof bodies are unchanged. The combined wrapper focus is now
checking those current inputs; this earlier result is not described as an
exact final closure.

The executable ordinary `Body_Tail` loop passed
`20261202T222224-d7389f581957` (1,304 modules / 101,979 declarations),
integrated as `2dd3ec5733` from `5571682883`. Its loop equality includes
rejection and non-exhaustion, with the complete original scan and saved
`Before` value. The three modules `ClosedRoutineFrames`, `MainPhysicalScan`
and `MainSingle` have the visibility-only differences above: 1,288 captured
modules match and 13 are regenerated. Its separate full-body source check is
queued on current delivery dependencies.

The ordinary-loop, application-statement and application-tail runtime chain
passed `20261202T222357-27de5b03bfba` (1,313 modules / 102,262 declarations;
34.10 seconds overall). Delivery `4f7fd17dae` integrates worker `4f36cadcdb`.
All 1,300 captured proof modules match; 13 are regenerated. The five runtime
families were exported from the idle audited workspace in a checked packet
with manifest SHA-256
`c3e026b83f6d338a238a4b9a9e305d0f7d3cc0399e8c33f09a2cba07d49bf653`.
Their authoritative source checks remain separate and active. The first three
runs used automatic one-worker/one-thread grants on CPU 5; the last used
CPUs 4, 6 and 7, automatic three workers/threads, within the shared host ceiling.

Independent Astra Max inspection of the pending source facade confirmed that
its ordinary-tail witness uses the same worker family, original source frame,
complete scan, stop and saved state as the audited executable loop. It found
no domain or parameter mismatch. This is a static review of the draft; the
source facade, combined endpoints and complete audit are still pending.

The older frozen source batch `20261202T174031-61e5399f074e` finished failed
at 22:15:41 UTC, after 16,494.645 seconds build and without an audit. Useful
completed objects remain retained; the diagnosed failures and killed candidate
are not counted as a successful combined source check. Native full validation,
final Lean/source assurance, regression applicability, Rosetta reconciliation
and closing delivery review remain outstanding.

### Complete scanner leaves and packed endpoints — December 2, 23:10 UTC

Four further focused Linux audits passed, with unchanged admitted domains and
complete returned-state/source comparisons:

| Scope | Run | Audited modules / declarations |
| --- | --- | --- |
| Function metadata append header | `20261202T223228-49a63f13a4a8` | 242 / 26,222 |
| Complete executable ordinary tail and its Static header | `20261202T223840-9431061691be` | 1,316 / 182,291 |
| Physical packed Unit/Main callbacks and public endpoints | `20261202T224406-dff6c045d9c9` | 1,880 / 209,931 |
| Ordinary loop and application statement source checks | `20261202T225107-c20c96552109` | 1,330 / 183,138 |

These are warm focused checks with fresh axiom audits, without kernel replay.
The first three used automatic one-worker/one-thread allocations; the last
used two workers/threads. Delivery commits `8613ef8fba`, `499412b43d`,
`6686eb3b68` / `b17a0fa045`, and `802585896b` integrate the respective repairs.
The application renderer uses an explicit equality witness through the existing
kernel-checked `CertificateWitness.kernel_exact` helper, with retained native
command lists abstracted during append reassociation. Neither its whole-body
equality nor its source tokens changed, and no numerical budget was raised.

The packed endpoint packet was exported from its idle successful workspace and
installed into idle delivery. Manifest SHA-256
`d37540d52e5e02b587495e3d2eff9f2e39df5c2205715eb096e9728c34455bf4`
binds 1,095 selected families and 17,520 artifacts. The existing installer checks
tools, source/dependency closures and every artifact before installation. The
new assignment candidate was deliberately excluded so its separately completed
object remains available. Source-gate integration and a fresh combined audit
remain required; this transfer is not itself validation of the final tree.

Current-source run `20261202T224344-b8114d49c5c7` passed the generic
`ScalarWorkerSource` facade and the repaired assignment candidate, auditing
106,246 declarations. It reused the assignment candidate successfully built
in 4,080 seconds during failed run `20261202T211431-6dbba039d9de`; that duration
includes the recorded suspensions. The facade constructs complete scanner
interpretations for the same physical worker family. Its authoritative source
assembly and public current-source endpoints are not yet validated together.

Ordinary source run `20261202T224632-52a55908893a` failed on three rendering
fields. Isolated run `20261202T225418-3120416c8513` also failed. The next
attempt, `20261202T225604-1febf3130024`, was interrupted after 563.818 seconds
without an audit: recursive whole-body lexing and tree reduction reached an
observed 44.7 GiB resident footprint. At the intervention, available host
memory had fallen to about 7 GiB. The lead interrupted the managed runner and
terminated its remaining reparented Lean child; available memory recovered to
about 52 GiB and the host OOM counter did not increment. The native audit and
separate shape candidate continued uninterrupted. The diagnostic directs a
smaller proof using the same flat tokens and constructor equations, preserving
the original complete equality. No solver allowance or Lean limit was raised.

At 22:49 UTC the ongoing native run's actual affinity and effective reservation
returned to four CPUs, guest IDs **0, 1, 2, 5**, matching its original `-j4`.
The rendering lane uses **3, 6, 7** and the shape lane **4**. Every observed
native descendant/thread, including the queued build/test followers, matched
the native mask. Completed native reports still contained only successful
records; three Z3 out-of-memory subattempts had successful Alt-Ergo alternatives.
They are not unresolved obligations and did not trigger a solver-limit change.

The latest regression reconciliation additionally identifies eight platform
fixture identities that copy all production Lean sources. After the final
proof snapshot is frozen, those eight and all 16 source-policy identities need
fresh checks. The original full regression remains failed. Conditional final
coverage is 837 retained original results, 12 prepared Rosetta results, 16
source-policy results, eight platform fixtures and one new nominal initializer
test: 874 distinct identities. Four queued counted-bound reruns replace four
of the 837 rather than adding identities. Native build/test followers remain
queued; complete native/Lean assurance and independent delivery review remain
outstanding. No completed-feature or merge claim is made.

The rendering repair then passed `20261202T230834-565507ebedc5`: 556 modules,
50,545 audited declarations, 19.275 seconds build (the repaired module took
11 seconds) and 8.289 seconds fresh audit. Commit `0b7849eb50` replaces the
recursive literal-lexing comparison with exact flat token lists and the existing
constructor equations. The complete conditional, alternative and read-body
equalities remain. This is not yet their final authoritative-token comparison;
the ordinary source checker and body source candidate are running separately.

The source migration is integrated into delivery, including the actual scanner
source inventory and constructed current-source endpoint witnesses. Independent
Astra Max inspection found no new admission premise or import cycle: all 119
predicate-profile field names, 108 body-candidate field names and 12 umbrella
fields remain. These are inventory counts, not a claim that their propositions
are unchanged: current assignment trees replace the old readings, while the
older scope/precedence lemmas are explicitly labelled as conditional model
facts. Final combined elaboration and assurance remain outstanding.

### Native representation and completed source leaves — December 2, 23:53 UTC

The complete `Body_Context` representation repair `cbed25ff34` passed focused
run `20261202T234229-607435ce6a2e`: the physical types, output-reader policy and
default initializer witness audited 76,771 declarations. The build took 56.598
seconds and its fresh audit 5.445 seconds, using one worker/thread on CPU 6.
The same native field types now apply to the `noUserCalls` role; active callers
derive them from their context validity, and default callers use the empty
context witness. Independent inspection accepted that repair. A subsequent
inspection found the separate path endpoint range omission, now under repair:
both endpoints must fit Ada's `Length_Value`, without requiring their order.
The earlier focused success does not validate that later change.

The isolated shape repair passed `20261202T223515-49964494e447` at 23:49 UTC:
664 modules and 154,671 declarations, with only the three standard foundations.
Build time was 4,426.841 seconds including prerequisites; the shape module
itself took 2,940 seconds and the fresh audit 10.765 seconds. Delivery
`45c897248f` integrates worker `31a814975d`. All 663 captured source keys matched
delivery at that integration. The retained `shape-terminal-223515.json.gz`
records 448 memory samples, approximately 10.36 GiB shape high-water RSS and
18.20 GiB for its preceding lower source leaf. The host OOM counter remained
one. This is a successful focused check, not a full delivery checkpoint.

Source batch `20261202T231125-a8ac5a4b66c7` finished failed at 23:46 UTC after
2,092.707 seconds of build. It retained the known loop transport rewrite
failure corrected separately in `175e57e90b`; no axiom audit ran. Its ordinary
source checker and output-consumer source checker completed in 384 and 1,983
seconds respectively. Their objects remain available for normal Lake input
checks; the failed batch remains failed.

The native audit continues on CPUs 0, 1, 2 and 5. The finished source and shape
jobs released CPUs 3 and 4. Path representation, package-global defaults and
static header/array-choice correspondence are the remaining focused repair
streams. They use the existing physical readers, native domains and full
result comparisons, including rejection. No native source or solver limit was
changed. Existing proof subthreads retain their selected Astra Max setting;
live lead settings and whole-team token/cost measurements are unavailable.
Complete combined assurance, final regression/Rosetta reconciliation and
independent delivery review remain required; PR #466 stays draft.

The package-default reader round passed `20261202T235617-6f3f479408ed`
(1,758 modules / 203,951 declarations, automatic three workers/threads on
CPUs 3, 4 and 7). The selected physical library now retains its existing
source-body and return contracts on native default frames, and the separate
packed default premise is derived from that same library. Worker `ab08eca641`
proves the complete masked Integer return and the complete current Boolean
condition result/effects against its independent current grammar. These
definitions and shared default contracts are integrated. Their propagation
through global object, specification and Unit results remains in progress;
the later path-domain repair still requires matching validation.

### Path endpoint domains and default interval cells — December 3, 00:14 UTC

The path/default-cell repair `c2d27d0630` passed focused run
`20261202T235139-9e024395faf2`: 969 audited modules, 76,837 declarations and
only the standard three foundations. The run used one worker/thread on CPU 6,
took 1,243.729 seconds overall and rebuilt 544 module families. Sampled maximum
per-Lean high-water RSS was approximately 2,030 MiB. `Region.Bounded` now bounds
both native endpoints while accepting reversed in-range intervals. Its
constructors, text-condition predicate and frame producers retain that fact.
`default_cells_contracts` covers arbitrary typed interval storage; the prior
singleton-table witness is derived from it with its public signature unchanged.

Runs `20261202T235037-d72a89b2bcdc` and the independent header attempt
`20261202T235120-5f0a996031fd` remain failed. Both encountered the same two
example-predicate qualification errors at `6438f8da57`, corrected in
`c2d27d0630`. No numerical proof budget was raised. The successful repair is
integrated; the final full audit has not run.

The idle header workspace first received the existing audited
`20261202T224406-dff6c045d9c9` workspace seed. After the path repair passed, the
existing exporter and lease-aware installer transferred 541 matching families
and 8,656 files from the new run, checking source/import/tool closures and
artifact hashes. The source packet manifest SHA-256 is
`e1e303e29cf7e5d4a9f48cf0219faf2af20a2d4c3d3f34147e00a12a6b645577`.
Three families that depend on the changed root `PhysicalLibrary` were excluded.
The recipient retains its transfer receipt at
`tmp/scalar-static-headers-470-dec2/tmp/control-verified-cache-20261202T235139-9e024395faf2.json`.
Its new static-bound and array-header check has started on CPU 6; this cache
transfer is not a successful validation of those new helpers.

### Physical static declaration headers — December 3, 00:22 UTC

Candidate `b84341c8e8` passed focused run `20261203T002106-93c0660fcc54`:
969 imported modules and 76,410 audited declarations, with only the three
standard foundations. Build time was 9.379 seconds and the fresh audit took
5.072 seconds on CPU 6, one worker/thread. The selected physical Integer
reader now supplies scalar constraints, named subtype and array-type bounds,
Integer declaration headers, anonymous array bounds and singleton choices.
The equalities retain complete results, including rejection and zero cursors;
array objects preserve the actual typed interval-cell store. The declaration
caller checks are separate and remain pending at this checkpoint.

The earlier attempts `20261203T001433-636beda51702`,
`20261203T001807-f848c3157cff`, `20261203T001906-ba767b4d83bf` and
`20261203T002020-a72ea44cc0c4` remain failed. Repairs qualified native types,
corrected dependent matches and normalized the existing call-record instances
and token spellings. No theorem premise, source domain, solver memory limit or
Lean numerical budget was relaxed. The failed 001906 attempt also hit the
elaborator heartbeat limit during that normalization; the final module builds
in two seconds at the same limit. Final combined assurance is still required.

### Native completion and static-header callers — December 3, 00:41 UTC

The preserved **warm Linux x86-64 complete native audit**
`20261202T150232-bff294c5404c` passed after 34,050.98 seconds: 81 units,
1,407 entities, 2,131 flow checks and 20,193 proof checks, or **22,324 total**.
There are zero justified and zero unproved checks. All 154 repository inputs
(141 Ada files, two GPR files, alire.toml and ten Python scripts) match delivery
`243076c35b` in both working bytes and Git objects; all 12 selected tool
executables match. The full 2,691-entry input comparison finds three
checkout-dependent differences: two generated Ada paths and the Alire settings
paths/index timestamp. A delivery-only index entry names an unselected package
and does not change the identical toolchain lock. The retained
[native comparison](native-terminal-20261203/input-comparison.json.gz) documents
these differences rather than claiming every environmental byte is identical.

The same-workspace build `20261203T003010-bdaecea7864d` passed in 14.05 seconds.
Binary SHA-256 is
`34779852376dc16b8c30422bffbf3958bf7ff656cb34115c9b5f235b46af89b5`.
The new nominal-array initializer test `20261203T003033-ab0362873591` passed
1/1; counted-bound regressions `20261203T003049-7272da2061bc` passed 4/4.
Their managed journals bind this binary, and their test bytes match delivery.
The four reruns replace retained identities; they do not enlarge the 874-test
final inventory. Final proof-dependent regression checks remain required.

The native policy remained 60 seconds / 1,000 MiB. The reports contain 14 Z3
and two cvc5 out-of-memory subattempts plus eight Alt-Ergo timeouts on 23
proof-tree nodes. Every node has a Valid alternative solver on that same node.
These are recovered subattempts, not unresolved obligations. At 00:23:31 UTC,
Package_Main_At's Why3 process had used 373 CPU seconds in 374 elapsed seconds
with no external solver process; later samples observed two cvc5 processes,
then Charge_Unit without an external solver. That describes particular phases,
not the fraction of the complete run attributable to each activity.
The [terminal summary](native-terminal-20261203/terminal-summary.json.gz) and
[resource diagnostics](native-terminal-20261203/diagnostics/native-resource-attempts-150232.json.gz)
retain the observations. All 81 unit reports, two aggregate reports and both
manifests are retained under the managed run's `proof-evidence` directory.
The archived SHA256SUMS describes the original reviewer-local packet; the
artifact manifest binds the retained compressed files here.

Static-header caller candidate `5ac01b481e` passed
`20261203T003929-0850b3b07734`: 1,359 modules and 103,769 declarations with
only the standard three foundations. It checks closed routine locals and the
Main declaration scan through the full physical header and array-object results.
The [independent static review](../../reviews/review-scalar-static-headers-20261203.md)
checked the source gates and direct worker wiring at `11519c7eee`; later
normalization and equality-composition repairs were kernel-checked by these
focused runs. Initial caller attempt `20261203T002154-09c94d06466a` remains
failed after 982.418 seconds of dependency rebuild: only the new Integer-arm
rewrite failed. The repair composes the same two established equalities
directly; it changes no domain, scanner result or numerical proof budget.

Package-global Boolean and constraint/subtype callback integration, the final
combined Lean/source audit, proof-dependent regression reconciliation and
independent delivery review remain outstanding. Native success does not
complete #444/#470 or authorize merging PR #466.

### Integrated static headers and package Integer wrappers — December 3, 00:47 UTC

Delivery `cd128d50f1` integrates static-header caller `5ac01b481e`;
`dd4f0fbdad` integrates package candidate `1f3e66e90c`. The latter passed
`20261203T004055-4870a1030d0d`, 1,826 modules and 204,706 declarations, with
a fresh 8.311-second audit on CPUs 3, 4 and 7 (three workers/threads). Its
public path carries the physical masked Integer callback through specification
exports and private state. The Boolean callback on that path is still inherited;
its replacement and the package constraint/subtype sites remain in progress.
This focused result is not a completed physical-Boolean or final-source claim.
Predecessor wrapper attempts `20261203T001508-17f6b1e682f6` and
`20261203T003940-01a5f1499693` remain failed; the fixes address a Boolean guard
projection and wrapper syntax/let normalization. Earlier successful object and
specification audits `20261203T000341-b10ea672c4e9`,
`20261203T000740-36f5a78ec1d9` and `20261203T001258-ab70dab0f555` are retained
with their original narrower scopes.

At an idle boundary, the existing transfer tools installed 721 matching audited
wrapper families (11,536 files) and all six static-header/caller families
(96 files) in the delivery workspace. Fifteen wrapper families were excluded
because their transitive inputs differ after the header integration. The donor
manifest hashes are
`96094339ac3fcc3f10ac9210aa082d439dc34044313dfe047fc7f9c547cc3df3` and
`c228d4b92e2e0ee22ccebd71d6047b3a9220c7212b97aac1f12a0425f9866db5`.
The [wrapper receipt](cache-transfers/20261203T004055-4870a1030d0d-receipt.json.gz),
[header receipt](cache-transfers/20261203T003929-0850b3b07734-receipt.json.gz)
and their adjacent manifests record the actual transfer. This is cache reuse,
not validation of the combined tree; normal Lake input checks and the fresh
complete audit remain required.

The idle failed source batch `20261202T231125-a8ac5a4b66c7` retains useful
completed objects, but the ordinary and output source-check closures both
include the subsequently changed PathBounds and ScalarCallTextComparisons.
They were not imported as exact-input audited successes. Preserve the warm
cache and let managed Lake determine rebuilds under the final inputs.

### Package-global observer design review — December 3

The [read-only review at `ac8e4bae32`](../../reviews/review-scalar-package-global-observer-20261203.md)
accepts bidirectional observed acceptance under the real static Boolean and
semicolon checks as sufficient for complete nonlocal object equality. It
requires the actual reached declaration histories, including the last failing
prefix, to supply name freshness, reserved-word exclusions, lookup separation
and table contents. Spec/private partial metadata and the separate local
completion behavior must remain exact. No reachable mixed-group discrepancy
was found by inspection; the universal comparison remains a proof obligation.

The selected independent design-review role was GPT-6 Astra at Max effort;
runtime settings and usage were unavailable. The original report is retained
unchanged (SHA-256
`91f72cc6aac607c7e15bee474c1012662e1366efdf543e6a6640b4f3634967ed`).
The reviewer subsequently took ownership of the new condition-model aggregation.
This earlier report is a design review of the inspected target, not independent
acceptance of that later implementation. Final implementation/delivery review
must use another reviewer. No proof, test, repository edit or GitHub write was
performed during the design review itself.

## Package condition and header closeout — December 3, 01:36 UTC

The package-global Boolean observer now has a checked, unconditional theorem:
`PackageGlobals.observed_condition (lib) : ConditionAgreement lib`. It compares
the physical and original readers under the Object's actual static-cursor and
semicolon observations. Reached name histories, fresh-mask spans, table
separation and singleton flow facts establish the domain; the public conclusion
does not ask for a semantic-agreement premise. Static success with condition
rejection, including nested XOR, remains possible and is handled by shared
rejection. This does not assert equality on arbitrary synthetic package states.

The implementation is `fa8c87d713`, integrated at `fbdd30683f`. Focused Linux
run `20261203T013039-c0eb8feac2cb` passed both the Boolean relation and complete
observer, auditing 1,794 modules and 204,236 declarations with the three standard
foundations. It used three workers/threads on CPUs 0–2. The earlier complete
condition-chain check `20261203T012532-6d4ca2e1ef81` also passed. The independent
observer *design* review predates its author's implementation of this theorem;
it is not an independent implementation review. Final review remains required.

The package Object's physical scalar-constraint callback now uses the actual
empty default array table in both global and local modes, while specification
subtypes use the reached state's array table. These full callbacks and their
callers passed `20261203T013155-c5da40eca823` at `77750b184e`: 1,843 modules,
205,119 declarations, four workers/threads on CPUs 3, 4, 6, 7. The final public
installation of the Boolean observer is still being checked; this component
success is not complete source assurance.

The fourteen condition module families were copied into the idle delivery
workspace from the successful observer run, after source/dependency and tool
hash checks. The retained donor manifest and recipient receipt under
`cache-transfers/20261203T013039-c0eb8feac2cb-*` record 224 compiled files and
1,793 source dependencies. A fresh combined audit is still required. Terminal
focused attempts, including failures and the superseded interrupted CPU-5
build, remain retained as their actual outcomes.

A separate lead AST/log census in `tmp/regression-reconciliation-20261203`
reproduced the 874 distinct final test identities: 833 original successes
subject to final applicability, 12 fresh Rosetta, four fresh counted-bound,
one fresh initializer, and 24 pending proof-dependent reruns. The four failed
original identities all lie in the pending source-policy class. The original
873-test run remains failed. An independent GPT-6.1 Sol High applicability
review is checking the retained dependencies before final acceptance. The
existing proof roles remain selected Astra Max; runtime settings and complete
team usage are unavailable.

### Final public caller gate — 01:37 UTC

`20261203T013628-bd5d68d1ce02` passed the complete generic public endpoint and
packed-application targets at `3c807ed032`: 1,907 modules and 210,524 audited
declarations, with build/audit phases of 15.644/7.451 seconds. The public
package callees now select the physical Boolean reader directly, and their
comparison theorem derives the observer internally. The public entry points
have no caller-supplied condition-agreement premise or Boolean callback override.
The result is integrated at `216f6dc8a4`; all 2,639 captured source inputs match
the combined delivery bytes. The earlier `013317-d96075f44662` attempt remains
failed because of a local implicit-file inference error; its successful source
dependency build was preserved and reused. An explicit theorem type/application
repaired the caller without changing its domain or result.

The combined code is frozen for the authorized Claude Fable 5.2 Max proof review
and the remaining 24 regression checks. The complete Lean/actual-source audit
is still pending. The native audit remains applicable; no native source or
solver-policy change was made in this proof closeout. PR #466 remains draft,
and feature merge still needs the owner's separate instruction.

The final public packet contributed 60 exact-matching module families / 960
files from `013628-bd5d68d1ce02` into the idle delivery workspace. Its retained
manifest and receipt name the 1,906 source dependencies and required fresh
recipient audit. The [independent regression review](../../reviews/review-scalar-regression-applicability-20261203.md)
confirms final-code applicability at `216f6dc8a4`, with no additional affected
test beyond the 24 pending identities. The census and its reproduction script
are retained under `regression-20261203`; their earlier HEAD describes their
inventory snapshot, while the review's addendum checks the final code bytes.

## Final affected regressions and complete audit launch — December 3, 01:48 UTC

Managed Linux run `20261203T014039-9a58221d761b` passed exactly the 24 selected
identities in 261.102 unittest seconds: all 16 source-policy methods and all
eight production-proof-dependent platform fixtures. The independent review's
acceptance addendum matches the command, log and expected identity sets, with
no duplicate, skipped or failed identity. All 2,869 captured inputs still match.
Current composed coverage is **833 retained plus 41 fresh = 874 distinct
identities**. The original full regression remains failed. Planned final Rosetta
record wording will require a replacement twelve-test render/fixture result;
it does not add test identities or justify another native/Lean proof run.

The complete Lean/source/module/axiom audit `20261203T014526-6ff4a50c1a64`
started against frozen `d8e5161c27`, with automatic eight workers/eight threads
per process and actual guest affinity 0–7. It uses applicable warm objects and
requests detailed provenance, not an independent kernel replay. Final outcome
is pending. A separate read-only Claude Fable 5.2 Max implementation review
started at 01:40:46 UTC on the same frozen commit; its applied settings were
verified before submission. It may use Read, Glob and Grep only. Neither run
is represented as a successful completion before its terminal evidence.

## Complete attempt, source repairs and memory constraint — December 3, 02:38 UTC

The complete run `20261203T014526-6ff4a50c1a64` ended **interrupted**, after
2,252.832 seconds, without reaching its fresh axiom audit. It reported kernel
source-equality errors in the old package bodies, statements and calls checks,
and a local initializer lemma still matching the old grammar constructors.
Three other modules exited with code 137 while available host RAM fell as low
as 0.409 GiB in the retained samples. The resource samples establish overlapping
dense Lean processes and severe host memory pressure, not a native solver
failure or a proven per-module peak. Kernel OOM messages are unavailable to
this sandbox. The later host `oom_kill` counter is four, but the sampler did
not capture its initial value, so that counter alone cannot attribute kills.

The lead first suspended several dense processes, then interrupted the already
failed complete run at 02:23:06. Completed objects and all run evidence remain
available. The compressed `lean-resource-20261203/` files are lead/monitor
diagnostics from `/proc` and signal decisions, separately labelled from runner
output in the artifact manifest. Every observed thread remained on CPUs 0–7.
Suspension alone did not free the suspended processes' resident memory.

The package repair replaces obsolete literal pins with existing current typed
body checks and their full-domain interpretation. The older package pipeline
is explicitly a conditional model theorem; the current packed endpoint carries
the current package `Actual.CheckedSource`. No native source, admitted domain,
solver budget or required source equality changed. `94d0b63f9f` also repairs
the initializer proof to use the current grammar and carries the existing Main
dispatch gate through the worker source structure.

The repaired helper batch `20261203T022911-59747774204d` passed: build 209.496
seconds, fresh audit 9.889 seconds and 190,982 declarations. It covers
`ApplicationPackageLocalInitializerEffects` and `ScalarInitializerMainSourceChecks`.
The affected package and public callers are now selected in managed run
`20261203T023607-325a774cb4fe`, with two workers, two threads per process and a
24,576 MiB per-process threshold. Its actual managed CPU mask is 0–1, within
the host's eight-CPU allocation. This deliberate reduction responds to observed
memory pressure on the 64 GB host; it does not change the general automatic
CPU default or create a new scheduler. Its outcome remains pending.

The [completed Fable review and response](../../reviews/review-scalar-final-proof-20261203/README.md)
retains N1–N5 and the review's limits. An independent Astra Max review of the
current source migration is underway. Complete Lean/module/source assurance,
affected regression reruns and final delivery records remain required. The
earlier 24-test success remains valid for its frozen snapshot, not a final
result on these later proof bytes. The complete native 22,324-check success
remains applicable because all native implementation inputs are unchanged.

## Package source check and kernel memory limits — December 3, 07:12 UTC

Focused Linux run `20261203T023607-325a774cb4fe` ended **failure**, exit 1,
at 07:12:05.821831 UTC. It started at 02:36:13.487637 UTC and took
16,552.029 seconds of managed elapsed time; its build took 16,542.755 seconds.
The six selected targets were the package bodies, statements, calls, actual
source aggregate, model imports and current scalar source endpoints. The fresh
axiom audit was never reached, so this run supplies no audited module or
declaration total. Its final `2301/2305` display counts build nodes, and its
307 successful build messages are partial build evidence.

Exactly two modules reported failures, both from the kernel's configured
24,576 MiB memory threshold during `decide +kernel`:

| Module and location | Complete obligation that remains unchecked | Reported build time |
| --- | --- | ---: |
| `ScalarOutputTextContractsFragment.lean:276:24` | `checked_fragment.flowDeclaration` | 712 s |
| `ScalarFlowWrapperSourceParts.lean:18:18` | `part_checked : Checked (outputImplementationPart4 ++ outputImplementationPart5)` | 463 s |

Both diagnostics say the elaborator reduced the `Decidable` instance but the
kernel reported **excessive memory consumption**. The full contexts and next
step are retained in the run log and managed diagnostic notes. These failures
require lead/Astra Max diagnosis over the same complete contracts before a
repair or rerun; no proof, domain or memory-limit change was attempted in this
round. The reviewed audit delta `82fd144d1a`, its twelve-target focused batch
and the final complete audit remain pending those prerequisite repairs.

The remaining queued work was preserved to completion. Successful builds
include both repaired package bodies/statements checks, current declaration
and worker source gates, `ScalarOutputConsumerSourceChecks` (1,647 s),
`ScalarCallFunctionInputSourceChecks` (951 s),
`ScalarCallConditionNativeLowerSourceChecks` (757 s),
`ScalarOutputTextWorkerFragment` (650 s),
`PredicateNativeHelpersCandidate` (2,454 s),
`ComposeBooleanArraySourceCandidate` (2,071 s),
`ComposeDeclarationSourceCandidate` (2,423 s),
`PredicateScalarBodyCandidate` (2,454 s),
`PredicateNativeShapeCandidate` (2,383 s) and finally
`PredicateBodySourceCandidate` (5,190 s). Completed objects remain in the warm
workspace. The terminal applicability check found all **2,630 captured source
identities and two tool hashes** matching delivery `4e1cacb22e`.

The command used two Lake workers, two Lean threads per process and
`-M24576`, with the recorded reason responding to the earlier host memory
exhaustion. All sampled threads had the managed affinity mask 0–1, within the
host ceiling 0–7. The 1,102 retained samples span 02:36:52–07:12:13 UTC at a
requested 15-second interval. The lowest sampled `MemAvailable` was
**20.186 GiB**, at 03:23:07.985246 UTC; the same point had the largest sampled
process RSS sum, **41.722 GiB**. These are point samples, and summed RSS can
include shared pages. The host `oom_kill` counter stayed at four, with no new
OOM observed. The sampler's raw `affinity_exceptions` field records differences
from the exact mask 0–7; its 0–1 entries are valid subsets. The terminal summary
separately checks that no observed mask exceeds the CPU ceiling. The proof tree
drained, worker reservations returned to zero, and the sampler exited cleanly.

The [managed run](runs/20261203T023607-325a774cb4fe/events.jsonl.gz) and
[full failure log](runs/20261203T023607-325a774cb4fe/reports/0/lean-focused.log.gz)
are retained with their original outcome. The
[resource samples](lean-resource-20261203/package-source-repair-monitor-20261203.jsonl.gz)
and [terminal/applicability summary](lean-resource-20261203/package-source-repair-terminal-20261203.json.gz)
are lead/monitor diagnostics, separately labelled from runner output in the
artifact manifest. Captured-input matching preserves the scope of the partial
build evidence; it does not establish the missing fresh audit.

| Round | Selected settings | Intended and achieved result | Available timing and usage |
| --- | --- | --- | --- |
| Package source gate, resource monitoring and retention | GPT-6.1 Sol High; runtime model/effort telemetry unavailable | Validate six package/public targets while preserving productive work; build failed at two kernel memory thresholds, completed objects and exact diagnostics retained, dependent gates held | 16,552.029 s managed; 16,542.755 s build; token/cost measurements unavailable |

The independent Astra Max source review is complete and found no consequential
proof defect in its reviewed changes; its static review remains separate from
kernel validation. Complete Lean/source/module assurance, the final affected
24-test run, final Rosetta tests and delivery promotion remain outstanding.
The existing native 22,324-check success is unchanged; native validation was
not rerun in this round. PR #466 remains draft and the #471 Rosetta mapping
remains provisional. No feature completion or merge readiness is claimed.

## Text and flow contract kernel checks recovered, December 3 at 12:30 UTC

Commit `be3d1156e1` changes the expected text of the forward
`Read_String_In_Flow` contract to 13 lexer inputs. Their maximum length is 121
bytes. Joining them with the original spaces exactly reconstructs the earlier
1,237-byte string. The expectation retains the 41 formal tokens and all 251
aspect tokens. The complete source extractor still requires exactly one
forward declaration. An independent Astra Max review compared both
representations with all 118,698 tokens of the authoritative Ada body, the
4,043-token text fragment and the seven flow-wrapper selections. It found
no source-level defect. [Independent review](../../reviews/review-scalar-flow-contract-memory-20261203.md)

Focused Linux x86-64 run `20261203T122217-eea517b60cb8` passed in 480.046
seconds on this commit. The text contract fragment built in 444 seconds and
the flow wrapper parts in 192 seconds. Their original failed run remains
recorded above. This check reused valid warm objects, used two Lake workers
and two Lean threads per process on CPUs 0–1, and kept the original 24,576 MiB
per-process ceiling. The build took 449.713 seconds. Its fresh 4.298-second
axiom audit covered 560 modules and 46,435 declarations. All 2,630 captured
source inputs, two tool hashes and 2,522 workspace inputs matched at the
terminal check. The package/public callers and complete audit are subsequent
gates. [Managed run](runs/20261203T122217-eea517b60cb8/events.jsonl.gz)

The Sol High monitor sampled 28 points from 12:23:42 to 12:30:27 UTC.
Available host memory stayed at or above 41.715 GiB in those samples.
The largest sampled process RSS sum was 20.955 GiB. Every sampled thread
had affinity 0–1, and the host OOM-kill counter stayed at four. Sampling
started about 79 seconds after the managed run began. These observations
describe the monitoring window. The delivery diagnosis and independent review
were assigned Astra Max. Actual runtime model/effort and token/cost telemetry
were unavailable. [Resource samples](lean-resource-20261203/flow-contract-clauses-monitor-20261203.jsonl.gz)
[Terminal comparison](lean-resource-20261203/flow-contract-clauses-terminal-20261203.json.gz)

## Twelve audit imports, December 3 at 12:34 UTC

`f7750347b7` applies the previously reviewed `82fd144d1a` delta. It adds
twelve explicit leaves to the complete audit root and retires four obsolete
modules. The independent review traced their replacements through the
current-source endpoint. [Source and audit review](../../reviews/review-scalar-source-repair-20261203.md)

Focused run `20261203T123331-2f4fbd1af155` passed in 53.850 seconds on
Linux x86-64. All twelve selected leaves built. The 21.981-second build
was followed by a 7.079-second fresh axiom audit covering 1,610 modules and
198,572 declarations. The managed allocation was two workers, two threads
per Lean process, CPUs 0–1 and 24,576 MiB per process. The first resource
sample landed after the run had finished, so no running memory measurements
are available for this batch. The terminal comparison matched all 2,626
source inputs, two tool hashes and 2,518 workspace inputs. [Managed run](runs/20261203T123331-2f4fbd1af155/events.jsonl.gz)
[Terminal comparison](lean-resource-20261203/scalar-audit-leaves-terminal-20261203.json.gz)

The audit-root change also affects the isolated private-axiom test. The
test imports the actual production `Audit.lean` and `AxiomAudit.lean` into
a fixture carrying `OutsideSilver.hidden`. `c72edbc9e8` prepares its new
independent imports and keeps the original hidden-axiom rejection checks
for both drivers.
Its identity joins the 24 previously selected proof-dependent regressions.
The six affected package/public targets are running as
`20261203T123518-17aee2401af5`.

## Expression_Step contract recovery and package callers, December 3 at 15:39 UTC

Linux x86-64 package/public run `20261203T123518-17aee2401af5` ended in
failure at 15:36:26 UTC after 10,861.970 seconds. The sole failed module,
`ComposeContractSourceCandidate`, reported excessive kernel memory at the
closed `refinement_fact_17` declaration after 2,878 seconds. It used two
Lake workers, two Lean threads per process and a 24,576 MiB ceiling. All
137 successful module builds remained in the workspace, including
`PredicateBodySourceCandidate` at 5,167 seconds. The build stopped before
the fresh axiom audit. All 2,626 source and two tool digests matched the
working tree before integration. Across 721 point samples the lowest
available RAM was 29.378 GiB and the highest process-tree RSS sum was
33.328 GiB. The sampler had one 45.414-second gap. All sampled threads
were on CPUs 0–1 and the host OOM-kill counter stayed at four.
[Failed build](runs/20261203T123518-17aee2401af5/reports/0/lean-focused.log.gz)
[Resource samples and terminal summary](lean-resource-20261203/scalar-package-public-terminal-20261203.json.gz)

Commit `dc4f3435ee` changes the proof of this one private equality. It proves
the complete reviewed file and the existing fragment select the same unique
`Expression_Step` forward declaration, then applies the checked fragment
theorem. An independent scanner found one 333-token semicolon declaration
and a distinct 95-token implementation header in the fragment, the 118,698
reviewed tokens, and the complete Ada source. All 94 formal tokens, six
return/global tokens, 128 precondition tokens and 105 postcondition/variant
tokens match. The existing full-file source bridge and theorem types are
unchanged. The reviewer’s recorded harness setting was GPT-6.2 Astra Max.
[Independent review and attribution](../../reviews/review-scalar-expression-step-transport-20261203.md)
[Exact reviewed patch](expression-step-kernel-20261203/expression-step.patch.gz)

Two supplementary single-field experiments ran on CPU 2 alongside the original
package run. At the deliberately reduced 4,096 MiB cap
`20261203T140918-2eae4c5e365a` reached the kernel limit. The identical proof
passed with a 10,240 MiB cap in `20261203T141344-bbc22268ac69`. Its outer
process took 71.424 seconds and recorded 8,441,712 KiB maximum child RSS.
[4 GiB experiment](expression-step-kernel-20261203/field-probe-rusage.json.gz)
[10 GiB experiment](expression-step-kernel-20261203/field-probe-10g-rusage.json.gz)

Canonical focused run `20261203T142211-e88fc58fb393` checked the complete
repaired module in a separate worktree. One worker and one Lean thread on
CPU 2 kept the 24,576 MiB production ceiling while the remaining original
predicate module ran on CPUs 0–1. `ComposeContractSourceCandidate` built
in 2,666 seconds. The entire build took 3,605.262 seconds and its fresh
axiom audit passed in 7.594 seconds over 859 modules and 71,667 declarations,
with `propext`, `Classical.choice` and `Quot.sound`. All 2,626 captured
sources, both tools and 2,518 prepared inputs matched the repair worktree.
Compared with the original caller batch, only the reviewed proof file differed.
The 229 monitoring points had a maximum process-tree RSS sum of 25.064 GiB
and minimum host available RAM of 29.358 GiB. The isolated sampler started
partway through the build. RSS sums can include shared pages.
[Focused audit](runs/20261203T142211-e88fc58fb393/lean-focused-evidence.json.gz)
[Input comparison](expression-step-kernel-20261203/pre-integration-inputs.json.gz)
[Resource summary](lean-resource-20261203/expression-step-contract-terminal-20261203.json.gz)

The repair workspace started with the idle, audited `013628` donor and
two matching transfer families from the successful `122217` check. After
the old caller run ended, delivery fast-forwarded to the exact repair commit
and installed the single focused `ComposeContractSourceCandidate` family.
All 16 packet files and six published compiled-object digests were verified.
The packet covers 858 source modules in the candidate’s import closure.
[Manifest](cache-transfers/20261203T142211-e88fc58fb393-manifest.json.gz)
[Install receipt](cache-transfers/20261203T142211-e88fc58fb393-receipt.json.gz)

All six package/public targets then passed in
`20261203T153748-0fbd869f8f8d` at two workers, two threads per process
and the 24,576 MiB cap on CPUs 0–1. The managed command took 57.053 seconds,
including 22.397 seconds of warm build and 8.078 seconds of fresh axiom audit.
It audited 2,276 modules and 231,278 declarations with the same three
foundations. The sampler’s first opportunity came after exit, so resource
and affinity observations for this short run are limited to its terminal
point and recorded managed allocation.
[Six-caller audit](runs/20261203T153748-0fbd869f8f8d/lean-focused-evidence.json.gz)

The complete Linux source, module and axiom audit began at 15:39 UTC as
`20261203T153939-82d8e6363584` on the integrated proof inputs. The
native 22,324-check result applies to the same compiler inputs. This
checkpoint precedes final proof, regression and Rosetta reconciliation.

## Complete native-input and Lean assurance, December 3 at 15:49 UTC

The complete attempt `20261203T153939-82d8e6363584` stopped after 335.966
seconds. Lean found two adjacent declaration documentation comments before
`Predicate.SourceBridge.InterpretedSource`. It rejected the second comment
during parsing. The other 67 successful builds remained in the warm workspace.
The build exited before the fresh axiom audit. All 2,626 captured source files
and both tools matched the primary checkout before the correction. Of 20
resource samples, the smallest available RAM was 50.642 GiB and the highest
process-tree RSS sum was 12.065 GiB. The host OOM counter remained at four.
[Failed complete run](runs/20261203T153939-82d8e6363584/reports/0/lean-proof.log.gz)
[Terminal summary](lean-resource-20261203/scalar-complete-recovered-terminal-20261203.json.gz)

Commit `d5ad252c3851d2ce365a5aadc0e496d0b2e4a96f` joins the two original
paragraphs into one declaration comment. The non-comment token stream,
imports, structure fields and proof terms match the previous source. The
corrected module checked in isolated tool run `20261203T154359-09bfe723e1c6`.
Managed run `20261203T154626-cc1d64e6219b` then built the complete
`PredicateSourceBridge`, `PredicateCorrespondence` and
`ProcedureMetadataSourceBridge` modules in the delivery workspace. Its fresh
axiom audit passed for 1,726 modules and 221,549 declarations. The three module
builds took 1.6, 1.6 and 1.7 seconds respectively. The first resource sample
came after the run ended. [Exact edit](lean-resource-20261203/predicate-source-doc-delta-20261203.json.gz)
[Three-target audit](runs/20261203T154626-cc1d64e6219b/lean-focused-evidence.json.gz)

On that source snapshot, complete Linux x86-64 run
`20261203T154755-d65493df8f4c` passed all 2,516 project modules and
audited **260,388 declarations**. The audit reported only `propext`,
`Classical.choice` and `Quot.sound`. The project source inventory, actual
source certificates, prepared workspace and compiled artifacts were checked
under the complete `Silver.Audit` root. All 2,626 source digests, two tool
digests and 2,518 prepared inputs matched the final proof checkout. This was
a warm incremental complete check on CPUs 0–1 with two Lake workers, two
Lean threads per process and 24,576 MiB per process. It used the validated
objects from the preceding focused runs. The build took 16.269 seconds, the
fresh audit took 8.697 seconds, and the managed run took 49.171 seconds.
A separate kernel replay was outside this invocation. Two late samples cover
the running audit and termination. [Complete evidence](runs/20261203T154755-d65493df8f4c/lean-evidence.json.gz)
[Complete log](runs/20261203T154755-d65493df8f4c/lean-proof.log.gz)
[Resource summary](lean-resource-20261203/scalar-complete-final-terminal-20261203.json.gz)

The native 22,324-check success in `20261202T150232-bff294c5404c` applies to
this final proof snapshot. All 154 native repository inputs matched in the
working checkout and Git tree. All 12 selected tool binaries matched. The
earlier comparison documents the three checkout-local differences and one
additional unselected index file. [Final native comparison](native-terminal-20261203/final-delivery-input-comparison.json.gz)

## Final regressions, Rosetta and independent review

The original complete run `20261202T131914-f4affa55c834` reported 869
passes, three failures and one error among 873 identities. The independent
review resolved the final 874 distinct identities, checked the changed test
fixture and its dependencies, and accepted 832 results from the original run.
Every one of its four unsuccessful identities passed in the final 25.
[Independent regression review](../../reviews/review-scalar-regression-closure-20261203.md)
[Identity partitions and input hashes](regression-20261203/final-acceptance.json.gz)

| Fresh evidence | Unique identities | Managed result |
| --- | ---: | --- |
| Nominal-array initializer | 1 | [20261203T003033-ab0362873591](runs/20261203T003033-ab0362873591/native.log.gz) |
| Counted-bound controls | 4 | [20261203T003049-7272da2061bc](runs/20261203T003049-7272da2061bc/native.log.gz) |
| Proof, source and platform fixtures | 25 | [20261203T155436-cce31f307344](runs/20261203T155436-cce31f307344/native.log.gz) |
| Rosetta fixtures on final metadata | 12 | [20261203T160115-90e6b1ca9f27](runs/20261203T160115-90e6b1ca9f27/native.log.gz) |

The 42 fresh results and 832 retained successes are disjoint. The additional
25-test run at the host's 8 MiB soft stack passed and is excluded from that
total. Its replacement ran at the documented 16 MiB setting on guest CPUs
0–7. The reviewer observed that limit in the parent, unittest child and Lake
fixture. The Rosetta parent had the same limit and its child inherited it.
The two accepted invocations took 284.233 and 12.209 managed seconds.
[Additional run](runs/20261203T154916-eeaa579bd0ae/events.jsonl.gz)
[25-test launch](regression-20261203/final25-launch-settings.json.gz)
[Rosetta launch](regression-20261203/rosetta12-launch-settings.json.gz)

The final renderer processed 1,782 cached tasks. Function definition adds
one faithful mapping, bringing Stage 1 from 93 to 94 relative to main.
Tau function and Named parameters improve existing mappings. All three
samples retain their application proof, build and execution evidence.
[Render log](runs/20261203T160049-e687acc47f95/native.log.gz)
[Mapped interfaces and outputs](../../../rosetta/assessment-scalar-expressions-20261130.md#final-delivery-reconciliation--2026-12-03)

Independent closing review checked the final proof source at `d5ad252c38`,
both complete assurance results and the 12 final public documentation and
Rosetta files over `b0a484f79e`. It verified the corrections to the
package-specification declaration wording and the reference to the current
physical package endpoint. The final readback matched all 2,626 Lean source
hashes, both tools, all 2,518 prepared proof inputs and all 65 Python test
sources. Six prose files received editorial corrections after the regression
review's byte observation. All 2,856 prepared Rosetta inputs still matched.
The sole change among the final 25's 2,856 captured inputs was
`rosetta/coverage.json`, which the 25 tests do not read and which the
final twelve exercise. [Closing source and evidence review](../../reviews/review-scalar-closing-source-evidence-20261203.md)
[Input and attribution readback](regression-20261203/final-input-and-review-readback.json.gz)

| Closing role | Recorded harness model and effort | Turn elapsed | Input tokens (cached) | Output tokens |
| --- | --- | ---: | ---: | ---: |
| Independent source and assurance review | GPT-6.2 Astra, Max | 1,270.272 s | 8,831,333 (8,770,176) | 18,880 |
| Independent regression applicability | GPT-6.1 Sol, High | 930.812 s | 5,826,349 (5,779,584) | 24,182 |

The delivery lead ran at GPT-6.2 Astra, Max. The review intervals include
waiting for inputs and overlap. Billing and whole-team cost were unavailable.
The last managed test finished 73 h 35 min 54 s after authorization PR #460
merged, including the service restart and overlapping implementation,
validation and review work. Current validation was on Linux x86-64.
