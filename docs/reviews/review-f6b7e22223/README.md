# PR #424 external proof review and repair

**Delivery authorized, 2026-11-30:** after accepting the validation/readiness
checkpoint below, the owner [instructed the merge of PR #424](../../session-memory.md#2026-11-30--merge-bounded-library-packages).
That authorization supersedes the pre-merge hold retained in this dated report.
No proof, regression or source change accompanies the authorization, and no
successor implementation is selected.

Reviewed commit `f6b7e22223154cb4b2c99a4d12f02b1862a630d8`, base
`c13e1cd302a2e5b694a40e37d2ae217bb23e139f`, on Linux x86_64, 2026-11-29.
The owner initially authorized all required repairs **without new proof runs**,
then authorized the described validation sequence with **“Proceed”** after the
source checkpoint and timing estimate. [Authorization](../../session-memory.md#2026-11-29--resume-package-review-proof-validation).
**Validation complete, 2026-11-30:** complete native and Lean/source assurance,
the current compiler build and independently reviewed complete regression
coverage have passed for implementation `7b1bcce6df`. The
[current capability checkpoint](../../bounded-library-packages.md#external-review-validation--2026-11-30)
records the evidence and retained failures. PR #424 is ready for owner review and
remains unmerged. Findings #437–#441 are repaired and validated in the PR; issues
remain open until merge. No merge or successor implementation is authorized.

Validation started from source checkpoint `e62ddae5fe`, reusing the complete native
workspace at `tmp/packages-416-proof-timeout` (prior branch
`fix/native-spans-416`, commit `06f4df6a02`) and Lean workspace at
`tmp/actual-name-step-416` (prior branch `fix/original-source-endpoint-416`, commit
`1a2cd6f8c2`). The original branches and untracked/ignored artifacts were retained
while separate validation branches used the repaired source. Normal runner
synchronization and dependency checks determined cache applicability. No cold
rebuild or new cache framework was used.

## Review and assessment

Claude Fable 5.2, explicitly selected Max, ran four specialist reviews and one
consolidation. All sessions completed; the report explicitly declares partial
coverage. No reviewer experiment ran. Preserve the reviewer's conclusions
separately from the implementing response:

- [Consolidated original report](claude-report.md).
- [Endpoint](claude-endpoint.md), [semantics](claude-semantics.md),
  [correspondence](claude-correspondence.md), [evidence](claude-evidence.md).
- [Recorded execution outcomes](claude-execution-outcomes.json).
- Implementing assessments: [source semantics](assessment-determinacy.md),
  [joint imports and wrapper](assessment-imports.md),
  [native admission, tests and records](assessment-native-followups.md).

| Finding | Assessment and repair | Tracking |
| --- | --- | --- |
| U1 | Confirmed blocker: nine filename stems are admitted but cannot complete the pinned pipeline. Exclude exactly those names, with an explicit toolchain purpose; preserve working spellings. | [#437](https://github.com/berkeleynerd/silver/issues/437) |
| L1 | Existing `ToolContract` has a model, but that model's build takes the caller's semantic witness. Bind source-only tools to a derived original-source reading. Restore the missing input-mode discriminator in `ProcedureArgumentsAt.value` first. No divergent complete Bundle execution was demonstrated. | [#438](https://github.com/berkeleynerd/silver/issues/438) |
| L2 | No joint `Imports` model was found and no contradiction was shown. Construct the complete shared reader/library instance before completion; do not defer the consistency gap. | [#439](https://github.com/berkeleynerd/silver/issues/439) |
| L3 | Expose bounds and runtime soundness for the actual program fallback, reusing the existing derivations. | Folded into #438 |
| L4 | Compose checked callee meanings into native wrapper evaluation, including failed paths and reached preconditions. Documentation alone does not complete this source-correspondence join. | [#440](https://github.com/berkeleynerd/silver/issues/440) |
| L5 | Wire package-aware negative tests through native source-derived metadata and the Python auditor. | [#441](https://github.com/berkeleynerd/silver/issues/441) |

Correct the associated record defects in the same delivery: package-specific
report origins and ownership, the separate capture-equivalence lemma, the
existing Lean implicit-state alias result, generated-path/input applicability,
and the three PR-added reassociation-advisory sites. None warrants weakening
an auditor or changing arithmetic merely to remove an allowed diagnostic.

## Confirmed admission failures

The pre-repair diagnostic **preceded the owner's no-new-proofs instruction**.
Managed run `20261129T181613-208ff8c1698e` tested 17 names in 140.327 seconds,
one worker on CPU 0, using the unchanged reviewed compiler. It was an experiment
completion, not proof success for all cases.

- `Calendar`, `Text_IO`, `Directio`, `Ioexcept`, `Machcode`, `Sequenio`,
  `Unchconv`, `Unchdeal`: admission succeeded; compilation exited 3. Each
  reported 68 proved checks, but Main carried three assumed-global and two
  assumed-termination warnings. The audit correctly rejected them.
- `Interfac`: admission succeeded; global-contract generation failed because
  the runtime expected `Interfaces` in `interfac.ads` and found `Interfac`.
- `Counter`, `Direct_IO`, `IO_Exceptions`, `Machine_Code`, `Sequential_IO`,
  `Unchecked_Conversion`, `Unchecked_Deallocation`: admission, proof/build and
  execution succeeded, with output ` 9` followed by newline.
- `GNAT`: admission correctly rejected the existing negative control.

The [retained diagnostic archive](../../evidence/bounded-library-packages-416-20261129/external-review-repair/name-diagnostic.tar.gz)
contains original inputs, per-case outputs, compressed producer reports,
compiler identity, launcher/probe and terminal records;
[archive digest](../../evidence/bounded-library-packages-416-20261129/external-review-repair/name-diagnostic.sha256).
The independent assessment matched 120 report artifacts and all original
source snapshots for the 16 generated workspaces. No extra artifact-integrity
framework or cold-proof requirement is introduced.

## Prepared source changes

The native name restriction, matching language/catalogue rules, source bindings,
certificates and initial report-policy tests are in `4ea77a170d`. The restriction
is case-insensitive and names exactly the nine demonstrated filename conflicts;
it does not classify their spelling as illegal Ada. No auditor rule was relaxed.

At the source-only checkpoint, the proof source contained the following repairs
**without elaboration or proof acceptance**. Subsequent validation is recorded
below:

- L1: `Program.unique` derives equality between arbitrary original readings of
  the same Bundle and reader configuration. `Program.observations` exports their
  ordered-check and all-environment execution agreement. Source-only parse,
  generation and build take the Bundle; both public assurance endpoints consume
  the agreement, with one artifact serving every original reading. The aggregate
  repair is `6321a15a32`, after the lower syntax and Main-header arguments.
- L2: `Actual.modelImports` constructs the closed joint instance from one shared
  recursive reader family, including failed calls, zero cursors, stop modes and
  empty tails. The complete audit root imports the model. Library dictionaries
  and recursive assembly are in `19fafa27d1` and `c1eb7a12ea`.
- L3 and the mode repair: `ddcd60d420` restores the input-mode guard and exports
  bounds/runtime safety for the program's actual fallback. It was only an
  intermediate L1 repair; selecting an assured reading alone did not establish
  agreement with every other reading, which the later commits supply.
- L4: `9771dc5dc5` composes actual native callees into wrapper evaluation and
  selectors, covering reached preconditions, changed storage and rejected paths.

L5 and the accompanying documentation corrections are integrated alongside
these changes. The existing package samples use unaffected names; these repairs
unlock no additional Rosetta mapping.

## Implementation and validation boundary

Formal work is split into Astra Max source-semantics, joint-reader-model and
native-wrapper streams with separate worktrees and file ownership. Root owns
name admission/correspondence, package policy tests, records and integration.
During source preparation the limit covered direct tools, editor/LSP checks and
tests: **no Lean, Lake, GNATprove or solver execution**. Certificate generation emitted unvalidated source
data only. Ordinary compiler builds and tests of existing audit code do not
establish proof acceptance.

The new Python package-policy tests passed in managed run
`20261129T190558-aea2bc68fdce`; earlier fixture-construction failures remain
failed in the ledger. The native package-policy test passed in
`20261129T190749-20df0c17e9a7` (4.092 seconds including ordinary probe build).
Both used one worker and exercised accepted reports plus ten isolated policy
rejections. They invoked no prover. SARIF and summary are regenerated for each
Python mutation so rejection cannot be attributed to stale companion files.

The [name and policy review](names-policy-static-review.md) found no implementation
defect but identified one test gap: an unwritten-state mutation cannot distinguish
per-procedure effects from a package-wide union. The added eleventh rejection
changes the `audit_state.flag` advisory's callee from `Reset` to `Replace`, which
writes only `Stored`. Both auditors reject it. The updated Python methods passed
in `20261129T193250-231007e3461d` (0.022 seconds), and the native method passed in
`20261129T193354-eb5ad0ac8ec1` (4.182 seconds including ordinary probe build).
These one-worker runs invoked no prover. Original logs and captured input maps
are retained under
[`nonproof-checks/`](../../evidence/bounded-library-packages-416-20261129/external-review-repair/nonproof-checks/).

Ordinary compiler build `20261129T191210-502d9d2aa488` passed with eight workers.
Five admission-test methods passed in `20261129T191309-94bc17e33c95`, covering
case variants of the new stems, preserved spellings, Standard exclusions and
existing toolchain exclusions. The current catalogue test passed in `20261129T191354-81bc6b379a14`;
none of these checks ran an application proof. Static checks also compared the
updated whole-source token literal and focused name fragment against the actual
Ada text. Kernel verification of those candidate inputs remains deferred.

The [independent static review](repair-static-review.md) inspected the native
wrapper composition, procedure-mode repair and actual-fallback exports. It found
no uncovered reached wrapper return or mode/fallback mismatch. It is not an
elaboration or proof result. Its optional selector corollary suggestion does
not weaken the existing representable-Bundle selector equalities.

The [independent recursive-model review](imports-model-static-review.md) checked
L2 separately from its author: rank decrease, local loop fuel, failed/zero-cursor
returns, all stop/empty-tail modes, normalization and shared Main/Completion
readers. It found no actionable source discrepancy; elaboration and complete
proof validation remain deferred.

The [independent original-reading review](original-reading-static-review.md)
checked the arbitrary-reading comparison and its actual consumption by both
public endpoints. It found no actionable discrepancy. Its reviewer authored the
separate Main scalar-header helper and reviewed only that helper's interface;
the [separate Main-header review](main-header-static-review.md) independently
checked its internals and found no actionable defect. Selected proof
authors/reviewers used GPT-6 Astra / Max; runtime-confirmed settings and
whole-team elapsed/token/cost measurements are unavailable. These are static
reviews, not proof results.

Final static checks parsed the changed Python sources and catalogue JSON, found
no added unfinished-proof/axiom/bypass markers, and traversed 1,683 local modules
from the `Silver` import root without missing imports or cycles. All new repair
modules are reachable. Local record links and edited-source whitespace were
checked; raw retained diagnostic output and the original assessment retain their
whitespace. No Lean elaboration was involved in these checks.

## Validation progress — 2026-11-29

The [native focused packet](../../evidence/bounded-library-packages-416-20261129/external-review-validation/native-focused/README.md)
records eight accepted complete-helper/unit checks: 30 flow and 233 proof
obligations across 15 entities. The failed body selector remains failed; its
public declaration selector supplies accepted coverage. A fresh compiler build
and all 43 post-repair name controls passed. There was no native source repair
in this validation round. The [complete native checkpoint](../../evidence/bounded-library-packages-416-20261129/external-review-validation/native-full/README.md)
then passed run `20261129T202741-0db6075092bf` at 00:48 UTC on November 30:
21,905 checks across 81 units and 1,370 entities, successful strict complete
coverage/provenance audit and actual outer exit zero. It took 4 h 20 min 36 s,
with eight workers and disclosed reuse of the successful session/cache namespace.
All 154 tracked native inputs and twelve tools matched primary at terminal;
generated checkout-path differences are recorded in the packet.

The [focused Lean packet](../../evidence/bounded-library-packages-416-20261129/external-review-validation/lean-focused/README.md)
retains three successful model audits and five failed attempts. The latest
success covers 908 modules / 90,380 declarations after four-file elaboration
corrections (`09ac843293`, originally `2148350483`). These are focused results,
not the complete package/source endpoint. The former monolithic wrapper proof
exhausted its heartbeat budget; `2fa90788be` replaces it with phase equations and
loop induction while retaining the public statement. The [independent delta review](validation-delta-static-review.md)
found no lost domain, path or source correspondence in either correction.

After native released the CPUs, isolated run `20261130T004958-58935b615192`
failed on broad simplifier traversals at the default heartbeat limit. Direct
continuation congruences in `933c5541ba` (originally `065bab040f`) then passed
run `20261130T005146-8fc8ef140e69`: a fresh audit of 790 modules and 85,812
declarations with the approved foundations. The [independent checked-proof review](wrapper-control-checked-review.md)
confirmed unchanged public statements, full domains, guards and loop behavior.
The [separate control packet](../../evidence/bounded-library-packages-416-20261129/external-review-validation/lean-wrapper-control/README.md)
retains both outcomes and their exact source delta. The failure remains failed.

The downstream focused joins subsequently passed. Run
`20261130T010245-ec148612ed5e` audited 995 modules / 92,352 declarations after
the six proof-body corrections integrated as `977cc81768`. The
[Signature and original-selection review](signature-selection-checked-review.md)
confirmed the full execution and storage domains and use of the same original
argument witness. Native callee run `20261130T010847-71a473be7ee8` then passed
809 modules / 86,455 declarations, and the wrapper/tool/name aggregate
`20261130T011059-38ac26b6aba2` passed 1,085 modules / 96,950 declarations.
The [independent join review](native-wrapper-joins-checked-review.md) accepted
the callee transport and reached-state guards integrated as `0623c18746` and
`4d63eada8f`. All three runs exited zero and audited only the approved
foundations. Their eleven preceding and successful attempts are retained in
the focused packet, including matching objects reused from failed batches.
These focused audits do not establish the complete authoritative-source endpoint.

The [import visibility review](import-visibility-static-review.md) accepted
exactly fifteen data-definition qualifier removals integrated as `17fe3c90a9`;
all bodies and theorem statements are unchanged. The
[seven changed source-certificate chunks](../../evidence/bounded-library-packages-416-20261129/external-review-validation/lean-source-chunks/README.md)
passed in `20261130T011847-2b94b546b766`: fresh builds and a 13-module /
28,213-declaration audit, actual outer zero, 850.760 seconds, eight workers/threads,
6,144 MiB per process and affinity restricted to CPUs 0–7.

## Final validation and disposition — 2026-11-30

The first authoritative-source union `20261130T013359-d1462217fc20` ended with
outer exit **one** after 12,869.1265 managed seconds. Only
`ApplicationPackageModelImportsLibraries` failed, on four private proof lookup/type
errors. Its 242 successful sibling builds remain retained. This
[failed run](../../evidence/bounded-library-packages-416-20261129/external-review-validation/lean-source-failed/README.md)
is not a successful union audit. It used three workers/threads on CPUs 0–2,
16,384 MiB per process and a recorded memory reason. Sampled summed RSS reached
28.84 GiB; that is an observation, not a proven peak.

The [four-line correction and independent checked review](import-private-proof-fields-static-review.md)
preserve every data value, theorem statement, domain, proof budget and source
equation. Only the private proof expressions now elaborate in proof contexts.
Author commit `67836dbd1a` is integrated as `7b1bcce6df`. The
[successful source retry and complete Lean provenance](../../evidence/bounded-library-packages-416-20261129/external-review-validation/lean-source-complete/README.md)
record:

- Source union `20261130T051337-c616b8fc3f4e`, outer zero: the two import modules
  rebuilt, 1,504 objects reused, fresh audit of 1,506 modules / 204,918 declarations.
  Managed elapsed was 27.214 seconds.
- Complete `Silver.Audit` run `20261130T051903-4326b88c55a2`, outer zero: six
  modules rebuilt, fresh audit of all 1,686 project modules / 220,190 declarations,
  using only `propext`, `Classical.choice` and `Quot.sound`. Managed elapsed was
  39.053 seconds. It includes the closed import witness, actual-source endpoint
  and authoritative source certificates.

All 1,796 governed inputs and both tools matched the final implementation and
captured provenance; 1,688 workspace inputs and 10,108 compiled files were
rehashed. Both successful runs used eight workers/threads on CPUs 0–7,
16,384 MiB per process and a 16 MiB stack. These were warm incremental builds
with fresh audits, not clean rebuilds or independent kernel replays. Native and
dense Lean used the shared eight-CPU allocation sequentially. All proof resources
were released before the final regression batches.

The [independent regression preflight](regression-reuse-preflight.md) selected
31 fresh tests. [All five final batches](../../evidence/bounded-library-packages-416-20261129/external-review-validation/regressions/README.md)
passed at frozen implementation `7b1bcce6df`, with actual outer exits zero:
eight source-policy, sixteen platform, five package-name, one catalogue and one
native-auditor method. The launcher recorded a 16 MiB stack, affinity 0–7,
eight managed workers, unchanged 2,011-input maps and unchanged compiler hash.
Actual discovery matched 822 distinct literal IDs / 813 normalized IDs.

[Independent final reconciliation](regression-final-reconciliation.md) accepted
**768 original full-run passes + 9 certificate-repair passes + 12 Rosetta passes
+ 2 Python package-policy passes + 31 fresh passes = 822 covered IDs**. The sets
are disjoint, with no missing, failed or skipped selected result. It checked the
actual retained and fresh outcomes, shared fixture defaults, relevant source/tool
changes and native evidence applicability. All 154 tracked native inputs and
twelve tools still match; the two generated checkout-path substitutions remain
explicit qualifications. The original full run remains **failed** (816 passes
and one fixture error among 817 executions). This is reviewed complete coverage,
not a fresh full-suite pass. No full-suite fallback is required.

| Finding | Validated disposition |
| --- | --- |
| U1 / #437 | Nine exact filename exclusions, matching language/catalogue/source bindings, eight complete native focused checks, 43 filename controls, fresh name/catalogue regressions and the complete native/source checkpoints. Working canonical spellings remain admitted. |
| L1 and L3 / #438 | Checked agreement between arbitrary original readings is consumed by both source-only pipeline endpoints; procedure input-mode discrimination and the actual-fallback bounds/safety exports are covered by focused joins and the complete source/root audit. |
| L2 / #439 | The shared recursive reader/library instance constructs `Actual.modelImports`; its consistency theorem and actual-source consumers are included in the successful source union and complete audit after the reviewed proof-reference repair. |
| L4 / #440 | Checked native callee meanings compose through wrapper success/rejection paths and reached preconditions. Independent join review and focused/complete source audits passed. |
| L5 / #441 | Shared negative fixtures exercise both native and Python package auditors, including the per-callee write-set control; all affected methods have applicable successful final results. No report acceptance rule was weakened. |

The source-only tool model and joint reader witness do not verify GNAT/GNATprove
or remove physical obligation-generation, permitted-elimination, pinned-solver
or compilation/runtime premises. The [assurance account](../../assurance.md#bounded-library-packages)
retains those boundaries. Earlier reviews and their partial-coverage limitations
remain history; the final reconciliation is a scoped evidence/readiness
confirmation, not a new comprehensive external proof review.

Implementation is `7b1bcce6df`. Evidence commits are `b3032510d8` (failed source),
`d8cb47ead7` (source retry/complete Lean) and `4573b2b369` (fresh regressions).
Current documentation follows those immutable input records. Findings are ready
for closure when PR #424 reaches main; they are not closed on this branch.
PR #424 is ready for owner review, unmerged, with no successor implementation
authorized. CLI memory was not updated.
