# Proof iteration efficiency

## Verification queue pilot — 2026-12-19

The [five-delivery replay](evidence/verification-queue-373-20261219/README.md)
for [#373](https://github.com/berkeleynerd/silver/issues/373) found long
intervals before the compiler proof finished and two expensive failed
attempts. It cannot establish that other work was ready. Apply the
[phase measurements from #626](https://github.com/berkeleynerd/silver/issues/626)
to retained runs first. Separate preparation, translation, solving, checking,
build, waits, retries and review where observed. Mark missing data and record
actual inputs, tool settings, cache reuse, concurrent work and resources.
Use [#381](https://github.com/berkeleynerd/silver/issues/381) for one
measured native bottleneck if justified. The
[roadmap](../roadmap.md#build-and-proof-performance-tracking--2026-11-29)
sets the current assessment order.

For [#670](https://github.com/berkeleynerd/silver/issues/670), compare the
next suitable group of two or three authorized increments after #661 with
a similar [delivery batch](planning.md#delivery-batches) sharing one final
checkpoint. Name the baseline, scope, owners and dependencies up front.

1. Keep one integrated candidate frozen. Prepare at most two independent
   increments in isolated workspaces within the authorized batch. Give
   each increment a named owner. Pause intake when both slots are filled.
   Reassess when work becomes ready, resources free up or a check fails.
   Start eligible checks promptly without waiting for a timer or a full batch.
   Use the [managed leases](proof-iteration.md#durable-history-and-workspace-coordination)
   and disjoint process-tree affinities within eight CPUs total. Preserve
   existing allocations and confirm memory and disk headroom first.
2. Require [focused checks](../development.md#proof-loop-and-validation)
   for changed contracts and affected callers and callees. Combine compatible
   commits before freezing the next candidate. Record the exact inputs.
   Require complete applicable native, Lean, source and provenance audits,
   build, regression, samples and independent review of the integrated result.
   Reuse evidence on other revisions only after checking applicability.
3. On failure, preserve the inputs and reports, hold dependent work and give
   one repair owner an isolated workspace. Check the repair and reassess
   invalidated evidence before resubmission. Stop overlap on resource conflict,
   unclear ownership or uncertain evidence. Return to ordinary validation.

Compare independently accepted capabilities of similar scope per elapsed
week and time to final review. Track queue depth, waiting, first failure,
resource cost, retries, invalidation and rework. Count elapsed overlap once.
Recommend adoption only if comparable work finishes sooner after overhead
with assurance intact. Record an inconclusive result if the comparison is
weak or no group qualifies. Stop if contention or rework erases the gain.
Use existing journals and required runs. No new service or solver policy
is needed for the pilot.

## Nested expression-function portfolio observation — 2026-12-03

The owner-approved [PR #466 review response](reviews/review-c266f90cd0-gemini-response.md)
adds Backlog [#475](https://github.com/berkeleynerd/silver/issues/475) under
[#373](https://github.com/berkeleynerd/silver/issues/373). Gemini reports that an
admitted two-call nested expression-function chain makes CVC5/Z3 expensive while
Alt-Ergo succeeds. The implementing team has not reproduced its probes or
obtained their artifacts. This suggests a bounded sequential-portfolio latency
question, not a demonstrated whole-portfolio proof failure.

The issue records the reported shape, existing linear-chain evidence and a
future complete-route measurement boundary. No experiment, portfolio/budget
change or additional #466 merge gate is selected. Application worker allocation
remains #432, whose scope excludes solver policy. The five November 29
workstreams below and this follow-up remain Backlog; the current language
delivery and Ravenscar/Jorvik order are unchanged.

## Build and proof performance tracking — 2026-11-29

The owner approved reopening [#373](https://github.com/berkeleynerd/silver/issues/373)
as the ongoing build/proof turnaround tracker, enriching #381/#382 and adding
two bounded follow-ups. The [dated decision](session-memory.md#2026-11-29--reopen-373-for-build-and-proof-performance-tracking)
selects planning and evidence organization now. Finish #416 / PR #424 before
competing implementation or experiments; all five implementation children remain
Backlog. The owner subsequently selected the
[review refinements](reviews/review-performance-tickets-20261129.md) for ticket
updates before returning to #424. This selects no new implementation milestone
and preserves the Ravenscar order.

The November 21 reduced delivery remains complete through PR #406, merge
`e554e1f088`. Milestone 24 and #377–#380, #383 and #384 stay closed. The reopened
umbrella and new follow-ups have no active delivery milestone; #381/#382 retain
their historical milestone-24 association. The dated sections below preserve
that completed phase and its evidence.

| Assessment order | Workstream | Smallest useful question |
| --- | --- | --- |
| 1 | [#432 — application-proof parallelism](https://github.com/berkeleynerd/silver/issues/432) | First compare proof workers on one frozen generated project, adaptively 1 → 4 → 2 or 8 within the managed share; then integrate only a selected production policy. Keep build jobs unchanged. |
| 2 | [#433 — Lean source-check cost](https://github.com/berkeleynerd/silver/issues/433) | Test the shared per-check scan/memory hypothesis on a small leaf before a large candidate; distinguish reduced work from factoring and dependency changes. |
| 3 | [#381 — native context and strategy](https://github.com/berkeleynerd/silver/issues/381) | Start with verified callee contracts and proof-safe selective context hiding; retain strategy comparison for a solver-bound residual. |
| Conditional | [#382 — Lean memory and scheduling](https://github.com/berkeleynerd/silver/issues/382) | Collect per-module and concurrent whole-workload memory passively during necessary runs; consult #433’s first result and require idle CPUs, ready work and simultaneous headroom before scheduling changes. |
| Small separate follow-up | [#435 — early native audit feedback](https://github.com/berkeleynerd/silver/issues/435) | Reuse complete-audit source policy in preflight and its selected-unit advisory classification after focused checks; retain the final complete audit. |

The [native diagnosis](https://github.com/berkeleynerd/silver/blob/d8b1a6140ddd0e90fc84b1d8fea9ab2dea285aff/docs/evidence/bounded-library-packages-416-20261128/native-performance-diagnosis/README.md),
[span-contract repair](https://github.com/berkeleynerd/silver/blob/d8b1a6140ddd0e90fc84b1d8fea9ab2dea285aff/docs/evidence/bounded-library-packages-416-20261128/native-span-repair/README.md)
and [Lean package checkpoint](https://github.com/berkeleynerd/silver/blob/d8b1a6140ddd0e90fc84b1d8fea9ab2dea285aff/docs/evidence/bounded-library-packages-416-20261128/final-lean/README.md)
provide measured starting points. Their pinned links refer to published PR #424
inputs and do not assert its final delivery is complete. Child issues hold
concrete baselines, hypotheses and completion criteria. The
[review disposition](reviews/review-performance-tickets-20261129.md#implementing-response)
qualifies the external causal and resource inferences. In particular, the long
native checkpoint used a fresh namespace without sessions under a changed
timeout policy, with existing solver-cache entries present; neither a general
warm-run baseline nor an entirely cold cache is established. Native context and Lean per-check costs may
share sensitivity to unit size, but that is a hypothesis, not established
profiling or authorization for decomposition work.

Use small matched comparisons with source/tool/policy/cache/concurrent-work
context recorded. Distinguish managed elapsed, tool phases and bounded CPU/memory
observations; keep fresh work, reused objects and audits separate. Overlapping
module or Why3 counters are not additive wall time; nominal solver timeouts do
not bound whole-run elapsed. Retain failed alternatives and reasoned no-change
outcomes. #432 needs a matching timed phase/cache baseline, strict acceptance
and report-record comparison, followed by the full route and an ordinary
package-mode sample at final integration. Generated-input bytes and transformation
counters are diagnostics for #381, not universally load-independent metrics.
No cold benchmark matrix or new measurement framework is required.

Prefer batching adopted changes with a useful feature checkpoint when it avoids
duplicate invalidation and fits the authorized scope; batching is not mandatory.
Do not assume linear scaling, 99% worker saturation or a whole-workload memory
bound of worker count times the prover’s per-process limit. The early-audit child
reuses the existing classifier rather than adding a second policy definition.

Preserve full declared domains, all required obligations, original-source
identity, kernel-checked correspondence and complete applicable assurance. Honor
the host's shared eight-CPU allocation and measured memory headroom through
existing reservations and process-tree affinity. Preserve productive runs and
caches; arrange the next handoff before a phase finishes and report coordination
waits separately. These practices need separate issues only when a concrete
defect appears. Scheduling belongs to #382; source-proof computation/dependency
changes belong to #433. The admission-parser concern in #398 remains deferred.

## Current selected package — 2026-11-20

This dated section records the phase completed on November 21; current tracking
is described above.

The owner approved the reduced [#373](https://github.com/berkeleynerd/silver/issues/373)
package: **“Approved. Proceed to completion and the accompanying PR.”**
The [dated authorization](session-memory.md#2026-11-20--reduced-proof-iteration-package-approved-for-delivery)
is on main at `a412827d6c`. It replaces the original requirement to complete all
eight increments before delivery. One delivery retains guidance in #383 and one
shared final validation and review checkpoint in #384, in
[milestone 24](https://github.com/berkeleynerd/silver/milestone/24).
The owner subsequently authorized fixing Claude's findings and merging PR #406
on 2026-11-21; see the [review response](reviews/review-8dc409b303-response.md).
PR #385 remains held. Work proceeds directly through
Codex: the owner's [stop-Worca instruction](session-memory.md#2026-11-20--stop-using-worca)
ends the former workflow requirements without changing existing authorizations.

| Issue | Selected scope |
| --- | --- |
| [#377](https://github.com/berkeleynerd/silver/issues/377) | Reconcile recovered allocation reporting; require `--resource-reason` for deliberate reductions on native `prove`, direct `tool gnatprove` and Lean proof commands. Preserve requested/automatic/actual reporting for build, test and arbitrary tools without a reason gate. |
| [#378](https://github.com/berkeleynerd/silver/issues/378) | Reconcile recovered native helper/check-kind recurrence, retain exact locations and repair the compiler fallback selector/no-selector family mismatch. Document metadata, reset and conservative family-hold limits. |
| [#379](https://github.com/berkeleynerd/silver/issues/379) | Add canonical whole-helper focused compiler checks using the complete audit's existing solver/budget definition; keep the 30-second policy and separate exploration state. |
| [#380](https://github.com/berkeleynerd/silver/issues/380) | Report minimal final-policy compatibility in existing managed summaries/preflight for the human complete-helper coverage review. Classify experiments honestly; no automatic proof dependency or success-coverage graph. |
| [#383](https://github.com/berkeleynerd/silver/issues/383) | Align `AGENTS.md`, `development.md` and iteration guidance with the delivered interfaces and limits in this same package. |
| [#384](https://github.com/berkeleynerd/silver/issues/384) | Exercise the focused path, affected regressions and applicable complete native/Lean/source/module/axiom assurance on final inputs; retain evidence reuse, settings, measurement limits and independent disposition in one shared checkpoint. |

Selected work is implemented and validated. Implementation review, selected
regressions, real focused compiler checks and complete final native/Lean
assurance have passed.
The original closing review accepted the delivery in
[PR #406](https://github.com/berkeleynerd/silver/pull/406). Claude subsequently
reported three material findings; their authorized repairs and refreshed evidence
are tracked in the [response](reviews/review-8dc409b303-response.md). Live status and worktree ownership belong on the
issues and [Silver board](https://github.com/users/berkeleynerd/projects/6); board
read/write access was available during this update. The original increments and
recovered branches remain preserved, with no issue closed by this planning step.

## Recovery and evidence basis

The previously unavailable commits are now recovered:
`5e91e71be572bbd1d8c9e793ab5c580c59e11568` (#377) and
`f4b7a9e75c3d278a926111e7e92c6da92e2bdc2f` (#378). Their changes overlap in
`run_history.py` and runner tests, and were reconciled serially. Historical focused
successes and reviews are useful evidence to inspect, not final current-input
validation. The recovered #378 implementation had a confirmed compiler fallback
family gap when selectors disappeared; this package includes its narrow repair.

The reassessment used the existing delivery packets rather than new benchmarks.
The [#370 native repair](evidence/scalar-procedures-20261115/native-recovery/README.md)
established a whole-helper success and complete delivery at the unchanged
30-second policy after proof-context repair. Earlier apparent success had reused
an experimental solver result; command settings alone did not establish cache
origin. The [#392 native checkpoint](evidence/named-scalar-arguments-392-20261117/complete-native/README.md)
also passed at 30 seconds. These support clear focused/final classification,
not a global solver-budget increase.

The [#370 delivery](scalar-procedures.md#delivery-assurance-and-validation)
already includes source representation/context improvements; the
[#392 Lean record](evidence/named-scalar-arguments-392-20261117/complete-lean/README.md)
retains a measured memory-driven process-thread reduction and successful cached
continuation. Lake already schedules independent dirty modules, the runner already
coordinates reservations, and [existing concurrency measurements](lean-concurrency.md)
show that process threads do not promise proportional aggregate throughput.
Preserve these delivered improvements without claiming the deferred experiments
below were performed. Different source, host, cache and concurrent-workload
settings do not support a controlled speedup comparison.

## Deferred increments and concrete triggers

- [#381](https://github.com/berkeleynerd/silver/issues/381) remains open in
  Backlog. Reconsider a bounded `per_check`/progressive/path comparison when a
  current unresolved whole-helper proof or measured representative hotspot
  survives the existing focused/context-repair approach. Preserve the residual,
  settings and reports before proposing that work. No standalone strategy
  experiment is required for this delivery.
- [#382](https://github.com/berkeleynerd/silver/issues/382) remains open in
  Backlog. Reconsider additional chunk/aggregate scheduling only when a necessary
  proof run demonstrates a material underutilized interval with independent
  ready work and sufficient memory headroom. Preserve matched timing, workload
  and reservation evidence before proposing automation. Existing Lake scheduling
  and managed resource controls remain available.

These are explicit owner-approved deferrals, not completed implementations.
Reactivation needs the owner's selection of the concrete demonstrated work under
[normal planning rules](planning.md); no new approval procedure is introduced.
These deferred increments are outside the blocking dependency path for #383/#384.

## Shared completion checklist

- [x] Reconcile #377/#378, repair the selected gap and pass affected regressions.
- [x] Implement and exercise #379/#380 on current delivered compiler inputs.
- [x] Align guidance in #383 with the tested command interfaces and limits.
- [x] Retain applicable complete final-input native and Lean/source/module/axiom
  assurance, regression coverage and independent review through #384.
- [x] Record actual settings, retained/fresh/cached evidence, failed attempts,
  measurement limits and final review disposition before closing selected issues.

The [Oracle](../oracle.md), admitted language, full declared domains, native
obligations, actual-source correspondence, provenance scope and fresh required
Lean audits remain unchanged. Resource-only changes preserve applicable caches;
runner edits refresh affected evidence according to the existing
[invalidation matrix](proof-iteration.md#input-changes-and-evidence-refresh).
Focused success does not replace complete assurance. No cold rebuild, mandatory
kernel replay, application-budget change, generic scheduler or telemetry service
is added. Neither elapsed compiler time nor historical sunk cost establishes a
new optimization's value.

## Delivery evidence and rounds

The original selected code was integrated at `f0a773fbcb`; commits through
`8dc409b303` changed only guidance and evidence. The subsequent external-review
repair `c2b60470ae` normalizes whole-unit recurrence scopes and adds two tests.
The [response](reviews/review-8dc409b303-response.md) records the refreshed
validation and all external findings; the figures below describe the original checkpoint.
[PR #406](https://github.com/berkeleynerd/silver/pull/406) is open. This includes
proof-only resource reasons, native recurrence/fallback normalization and query
isolation, canonical focused checks with shared unit coverage auditing, and
rejection of contextual inlining as whole-helper evidence. The
[independent implementation review](reviews/review-proof-efficiency-373-20261120.md)
accepts that code after three findings were repaired and rechecked. It also
establishes the final 757-ID test inventory. The [regression packet](evidence/proof-iteration-efficiency-373-20261120/README.md)
records 282 fresh affected-test passes in run `20261120T152415-e5e1f5ee6934`
and 475 reviewed retained passes from the prior complete Linux suite. The
[final checkpoint](evidence/proof-iteration-efficiency-373-20261120/final/README.md)
passed on Linux x86-64: the native build check accepted both up-to-date binaries;
the complete native audit covered 78 units, 1,252 entities and 19,726 checks;
and Lean freshly audited all 1,035 modules and 166,332 declarations with only
the three permitted foundations. All three final commands used automatic
22-worker grants and a recorded 16 MiB invoking stack. The native full run
reused solver sessions/cache; Lean reused its prepared objects without independent
kernel replay. The
[independent delivery review](reviews/review-proof-efficiency-373-delivery-20261120.md)
accepted evidence candidate `4fafe1592b` with its historical wording correction
at `2b554549a0`; its internal findings were resolved. Selected issues remain open/In review
until merge. #381/#382 remain open/Backlog and PR #385 remains held.

Host cache restoration dominated this delivery: native preparation took
10,713.478 seconds and the dense Lean continuation took 9,516.298 seconds,
overlapping with other work. Its earlier interrupted attempt and successful
parallel chunk continuation are retained in the
[preparation record](evidence/proof-iteration-efficiency-373-20261120/preparation/README.md).
On those prepared caches, final native validation took 48.245 seconds and final
Lean validation 26.960 seconds. These different scopes do not establish an
optimization speedup; no controlled benchmark was selected. No runtime model
confirmation is claimed. CLI memory was not updated.

The owner-authorization commit was recorded at **2026-11-20 15:06:13 UTC**
(`a412827d6c` author/committer timestamps). The table records launch selections
reported by the lead, not independently verified runtime model/effort settings.
Token usage, billed cost and whole-team model cost are unavailable; elapsed tool
time is not a substitute for those data.

| Round/work | Selected model and effort | Outcome/evidence boundary |
| --- | --- | --- |
| Recovered-patch cost assessment | GPT-6.1 Sol, Extra High | Recommended preserving compact reporting/recurrence changes, repairing the family gap and reducing routine reason gates; read-only assessment, no proof or benchmark. |
| Proof-payoff reassessment | GPT-6 Astra, Max (version not independently confirmed) | Recommended canonical focused checks/minimal readiness and deferring standalone strategy/scheduling experiments; existing delivery evidence only. |
| Runner recovery, #377/#378 | GPT-6.1 Sol, Extra High | Recovered/reconciled changes integrated as `6a8ff7f41c` / `c6f3e997f1`; 124 recovery-commit fixture tests passed. Native Python execution on Linux x86-64 with mocked proof/tool/platform routes; no compiler/Lean assurance claimed. |
| Focused policy/readiness, #379/#380 | GPT-6.2 Astra, Extra High | Entry point, classification and coverage repairs integrated through `f0a773fbcb`; 119 affected runner/auditor tests passed on the coverage-repair candidate. Retained producer-report checks are historical evidence; final integrated checkpoint remains separate. |
| Planning/guidance, #383 | GPT-6.1 Sol, High | Scope/roadmap/Worca guidance integrated as `b1f55e5126`; issue bodies, statuses and dependency edges updated and reread on the live board. Tested interface guidance aligned with `f0a773fbcb`; local links/whitespace checked. CLI memory not updated. |
| Independent implementation review | GPT-6.2 Astra, Extra High | Accepted `f0a773fbcb`; three findings repaired and rechecked, real retained report comparisons and regression applicability reviewed. Observed interval 15:14:26–15:27:01 UTC (12 min 35 s); final assurance remains separate. |
| Preparation and final monitoring | GPT-6.1 Sol, High | Both preparation jobs passed; the final native run also passed. Retained samples distinguish observed resource use from bounds; the monitor had no job-control authority. |
| Regression evidence collection | GPT-6.1 Sol, High | Archived the successful 282-test affected run and reconciled all 757 current IDs with 475 reviewed retained passes; 33 additions, no uncovered test. No test rerun or proof execution. |
| Real focused compiler checks | GPT-6.1 Sol, High | Run `20261120T161257-f32638bcdacc` proved all eight checks for `Decimal`; `20261120T161351-6de9c718e3ad` covered all three unit entities and 18 checks. Both exercised the canonical focused commands on Linux x86-64, with three requested/granted workers and the recorded resource reason. |
| Assurance evidence collection | GPT-6.1 Sol, High | Preserved the completed old-runner preparations and final current-runner build/native/Lean records, source/tool identities and cache origins. No rerun or performance inference by collection. |
| Lead integration and checkpoint, #384 | Model/effort unavailable from live runtime | Final build check passed in 3.196 s, full native audit in 48.245 s and complete cached Lean/fresh audit in 26.960 s. Independent delivery review accepted the complete evidence; repository defaults are not reported as observed live settings. |
| Independent evidence and delivery review | GPT-6 Astra, Extra High | Accepted `2b554549a0`; the initial evidence pass took 3 min 10 s and the final pass 5 min 24 s (18:47:33–18:52:57 UTC). Verified final report/source/tool/artifact identities and retained-test applicability; the stale preparation opener was corrected. No open material finding or new proof/test execution. |

## External review and repair — 2026-11-21

The [original Claude review](reviews/review-pr406-claude-20261120.md) reported
one medium recurrence defect, two low record defects and six informational notes.
The owner authorized fixing the material findings and then merging PR #406.
The [response](reviews/review-8dc409b303-response.md) preserves all nine
findings and dispositions. The [independent repair review](reviews/review-pr406-repairs-20261121.md)
accepted candidate `5dc7d8efd0`; [repair evidence](evidence/proof-iteration-efficiency-373-20261120/repair-20261121/README.md)
records current-input native and Lean audits, the build check and the
759-ID test inventory. No extra language capability or deferred experiment was
added to this repair.

| Round/work | Selected model and effort | Outcome/evidence boundary |
| --- | --- | --- |
| External review | Claude Fable 5.2, Max | Direct CLI review of `8dc409b303`; one medium, two low and six info. Original report and actual usage/settings retained separately; no Worca. |
| Unit-scope repair | GPT-6.1 Sol, Extra High | `c2b60470ae`; baseline reproduces the defect, repaired two-test check and all 42 runner tests pass. No native/Lean execution by this agent. |
| Record corrections and external archive | GPT-6.1 Sol, High | Preserved the report exactly, corrected retained-auditor applicability and stale roadmap status; no re-execution or invented external evidence. |
| Lead final checkpoint | Live model/effort not independently exposed | Complete cached native and Lean audits plus build passed on repaired inputs; automatic allocation and original caches retained. |
| Repair evidence collection | GPT-6.1 Sol, High | Archived actual current-input outputs and reconciled 759 test IDs without rerunning proofs or tests. |
| Independent repair review | GPT-6.2 Astra, Extra High | Accepted `5dc7d8efd0`; verified repair source, current complete records and all 759 test IDs. Observed interval 02:40:48–02:50:22 UTC (9 min 34 s), including validation/archive waits; no repair or validation outstanding. |

Selected model/effort records are launch settings, not independent runtime
confirmation. Repair-agent tokens and billed cost are unavailable. Historical
external CLI counters retain their own scope in its archive.

## Historical plan and handoff — superseded on 2026-11-20

The text below preserves the original 2026-11-10 selection and 2026-11-17 recovery
handoff as history. Its all-eight completion requirement, unavailable-artifact
status and Worca workflow descriptions no longer govern current work. The reduced
selection and recovered status above take precedence.

### Authorization and order

On 2026-11-10, after discussing #370's proof cost and concrete enforcement,
the owner instructed: **“Add this as our next unit of work. All of these
optimizations should be implemented to resolve the relevant ticket / roadmap
item.”** [Session memory](session-memory.md#2026-11-10--proof-iteration-efficiency-authorized-as-the-next-unit)
records the authorization. [#373](https://github.com/berkeleynerd/silver/issues/373),
in [milestone 24](https://github.com/berkeleynerd/silver/milestone/24), owns one
coherent tooling and proof-workflow package with one shared final checkpoint.

Scalar procedures [#370](https://github.com/berkeleynerd/silver/issues/370)
and its [#29](https://github.com/berkeleynerd/silver/issues/29) companion merged in
[PR #371](https://github.com/berkeleynerd/silver/pull/371) on 2026-11-17.
Preserve their evidence and the separately authorized Worca implementations
below. No intervening language expansion is selected. Current-main integration
and complete successor validation remain pending.

Closed [#8](https://github.com/berkeleynerd/silver/issues/8),
[#246](https://github.com/berkeleynerd/silver/issues/246) and
[#39](https://github.com/berkeleynerd/silver/issues/39) are historical predecessors,
not reopened work. Build on the existing [iteration controls](proof-iteration.md),
[development policy](../development.md#proof-loop-and-validation) and managed
`dev.py` / `check_lean.py` runners. Use their task records, caches and reservations;
no generic scheduler, telemetry service or proof-identity framework is selected.

### Current handoff — 2026-11-17

The owner subsequently confirmed the Worca artifacts unavailable and selected
[named scalar arguments #392](named-scalar-arguments.md) as the immediate language
work while recovery awaits. This package and all eight increments remain open;
the implementations and explicit PR #385 hold are preserved. The remaining
handoff below applies when the original branches and evidence become available.
No #373 implementation was started during the current recovery investigation.

The existing eight increments #377–#384 retain one shared final checkpoint in
#384. [#377's issue record](https://github.com/berkeleynerd/silver/issues/377#issuecomment-6821158029)
reports Worca's local implementation at `5e91e71be5`, with focused tests passed
and review/integration outstanding. [#378's record](https://github.com/berkeleynerd/silver/issues/378#issuecomment-6834054115)
reports local implementation `f4b7a9e75c`, focused successes and a remaining
selector-family recurrence gap. Both branches are absent from this checkout and
the current GitHub branch list; obtain their exact commits and evidence before
review. Integrate serially because their runner and test changes overlap.

[#379](https://github.com/berkeleynerd/silver/issues/379) is the first unstarted
coding increment: establish the canonical focused/full compiler policy and
experimental-result classification. Start from the delivered #371 policy and
evidence; its native recovery retained the canonical 30-second policy. The
historical mismatch below does not by itself justify larger budgets.

The owner's current request authorizes this assessment, without taking over
the Worca streams or lifting the explicit hold on draft
[PR #385](https://github.com/berkeleynerd/silver/pull/385). No successor code is
changed in this closeout. All milestone-24 issues remain open. Board access lacks
`read:project`; issue-recorded status is not independently verified board status.

### Problem and decisions to settle

#373 records the concrete #370 observations: the complete compiler configuration
used a 30-second timeout while focused trials used 100,000 steps, no timeout and
a 1,000 MiB limit. Successful retained solver attempts beyond 30 seconds expose
policy incompatibility; cached attempts alone do not establish a speedup.
Settle this mismatch before choosing the shared compiler policy. The separately
pinned application proof policy remains unchanged.

Line/column-based failure keys and selector-path scopes can lose recurrence
across ordinary edits. Certificate chunks offer parallel work, while substantial
aggregate `kernel_exact` reconstruction is serial; hardware thread counts do not
promise equal aggregate speedup. Earlier aggregate timings with different source
or machine inputs are not controlled comparisons. Select context decomposition,
splitting strategy and aggregate reservations from bounded current evidence.

### Required implementation and completion checklist

All items belong to #373; a partial optimization does not finish the package.
Keep reviewable commits while sharing final validation. If a real scope split
becomes necessary, record the increments and their issues together under
[planning guidance](planning.md#delivery-batches), without silently dropping work.

- [ ] **Canonical focused/full compiler policy.** Add a focused compiler-proof
  path to the existing runner using the complete audit's canonical solver/budget
  definition. Preserve whole-helper contracts and separate exploration workspaces.
  Keep explicit experiments available and label successes incompatible with the
  final policy as experimental, rather than final-policy readiness.
- [ ] **Resource override reasons.** Preserve automatic available-worker grants
  and hardware-default Lean process threads. Require a retained reason for a
  deliberate reduction below the available allocation/default; automatic grants
  reduced by managed reservations remain ordinary behavior. Report requested and
  actual settings, reassess overrides each run and preserve applicable caches
  when only resource allocation changes.
- [ ] **Stable recurrence.** Extend existing diagnostics to recognize the same
  helper/check-kind across moved lines and selector paths where producer metadata
  supports the identity. Retain exact locations, distinguish unrelated helpers
  and require the concrete diagnosis/next hypothesis at the existing recurrence
  boundary. Missing metadata still requires agent judgment; no automatic retry
  or new arbitrary retry limit is selected.
- [ ] **Final-policy readiness and small-target feedback.** Expose compatibility
  in managed summaries/preflight and use it in the existing complete-helper
  coverage review before expensive integration. Check changed Lean interfaces
  and helpers with the smallest applicable targets before larger consumers.
  Single-check/single-solver diagnostics do not replace whole-helper success or
  complete native and source-corresponding assurance over full declared domains.
- [ ] **Demonstrated proof strategy and scheduling.** Carry forward applicable
  #370 repairs. Reduce targeted proof context through proved helper contracts;
  compare `per_check` with progressive/path splitting on a demonstrated residual
  or representative hotspot, then adopt the demonstrated useful strategy. The
  comparison may retain the existing strategy when it performs best; completing
  that experiment does not itself establish a speedup. Retain unsuccessful
  alternatives honestly. Schedule independent dirty
  certificate chunks with available workers, then the serial-heavy aggregate
  with an appropriate reservation when other useful work is ready. Preserve
  process-thread defaults and memory headroom; serialize dense work when combined
  needs exceed resources. Do not raise global steps/memory without a corresponding
  failure and focused evidence.
- [ ] **Tests and guidance.** Cover common focused/final settings, experimental
  classification, override reasons, recurrence across moved lines/selectors and
  final-policy compatibility. Align `AGENTS.md`, `development.md` and linked
  iteration guidance with actual runner behavior. Keep proof-decomposition
  judgment explicit rather than promising automatic optimality.
- [ ] **Validation and closeout.** Exercise the focused path and readiness checks
  on current delivered compiler inputs. Retain relevant runner regressions,
  required complete native and Lean/source/module/axiom assurance on final
  affected inputs, applicable cache reuse and independent review. Record matched
  input/settings/cache/concurrent-workload scope for timing claims, elapsed/CPU/RAM
  observations and measurement limits. Use bounded matched checks or necessary
  validation, not speculative broad benchmarks. Keep #373 open until every
  selected item is implemented and validated, or an explicit owner scope decision
  changes the remaining work; planning publication does not close it.

### Assurance and evidence boundaries

The [Oracle](../oracle.md), admitted language, full input domains, required native
obligations, actual-source correspondence and provenance scope remain intact.
Fresh applicable Lean coverage/module/axiom audits remain required on cache hits.
Retained successful proof objects may be reused under the existing invalidation
rules; complete assurance and current-input provenance cannot be replaced by a
focused result, hash exception, narrowed domain or suppressed check.

Record actual implementation commits, failed and successful runs, selected
settings, measurement scope and final independent disposition here and on #373.
No timings or implementation evidence are asserted by this plan. It authorizes
no application-budget change, deferred capacity research, mandatory kernel replay,
artifact-security infrastructure or extra approval ceremony. This planning-only
change needs consistency, link and whitespace checks; CLI memory was not updated.
