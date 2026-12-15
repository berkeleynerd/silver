# Independent delivery and critical proof review of Silver PR #553

**Source verdict — 2026-12-15.** I found no blocking discrepancy on the
documented domain of #418, #547–#551 and #554. I compared
`a17fcdb8bf6fecd03f3e8cb507ff793e99955f2f` with
`c5536ea9c63586da8d8230780a6c1944ecbb69ab` in `tmp/static-tasks-418`.
I reviewed the implementation, proof correspondence, claims and selected
evidence. The lead retains responsibility for complete current-input
qualification, the final delivery record and issue reconciliation. The
owner retains the merge decision.

## Admission and preservation, #547 and #548

* The grammar in `docs/static-tasks.md` matches the calls in
  `src/silver_output_profile.adb:11704–11802`, `src/silver_static_tasks.adb`
  and `src/silver.adb:825–850`. `StaticTaskInventory`, `StaticTaskMain`,
  `StaticTaskTraversal` and the `StaticTaskInspect*` proofs retain the
  same byte slices, unit boundaries, 4,096-byte limit and shared charge
  of at most 63 operators. A worker match alone need not establish the
  final semicolon. Successful traversal reads every body, the package
  footer and trailing trivia. Main must be the matching null procedure.
* The prior physical-reader finding is resolved. In `proof/Silver`,
  `StaticTaskPhysicalUnit.completion_prefix` and `physical_body` reach
  the direct protected completion from the declaration history.
  `StaticTaskPhysicalCalls.declaration_iff` and `run_native`, followed by
  `StaticTaskPhysical.comparison`, `selection_iff` and `packed_safety`,
  cover rejected and successful readings on reached frames. This avoids
  assuming a successful finite package reading of a task suffix. I checked
  the shared changes to action seeds, the protected completion and ALI
  header, and the source-shape inventory alongside the semantic changes.
  The inherited worker interpretations, contracts and unit-source premises
  remain explicit.
* `ProtectedToolRoute` and `StaticTaskToolDriver.finite_dispatch` retain
  finite precedence. Task selection requires an actual finite decline.
  The finite worker and witness indices and zero-worker route remain
  available. The admitted task inventory has one singleton, one or two
  matched workers in declaration order, and exactly one direct
  parameterless protected call per worker loop. Every declared operation
  is used. Two workers may share a target.

## Execution and interference, #549 and #543 F3

`StaticTaskSourceSafety` connects installation, initializers and the selected
checked actions on fitting frames. Independent literal defaults in distinct
cells justify the modeled initialization order. `StaticTaskPrefix` and
`StaticTaskHistory` cover arbitrary finite schedules, including waits and
preemption. A worker may run while its peer activates, after elaboration.
Main becomes available after activation. A holder excludes intervening
changes to the shared frame until the selected action releases the lock.
The action preserves the effect restrictions and emits no caller result
or external event. Worker control has no terminal edge. Returning from
Main leaves the partition active. Availability of a step supplies no
fairness, bounded waiting or individual progress guarantee.

The task route excludes ordinary wrappers, getters, output prefixes and
copy-back. The exclusion proof and `tests/test_static_task_inventory.py:232–240`
cover the finite wrapper control and rejection of the two-getter form
with tasks, even with a null Main. There is no admitted multi-acquisition
copy-back path requiring an additional interference rule.

## Obligations and delivery, #550

* `StaticTaskToolDomain`, `StaticTaskToolSafety`, `StaticTaskToolPipeline`
  and `StaticTaskAccepted` distinguish initializer and action discharge
  from each worker's activation, effects, call, acquisition, ceiling and
  nontermination duties. Ceiling and nontermination require distinct
  physical witnesses for each worker. Scalar checks need coverage and
  refinement or legitimate elimination. Source validity and finite action
  discharge precede pruning.
* The earlier observation mismatch is resolved in
  `StaticTaskDelivery.delivered` and `physical_delivered`. The observation
  is issued for the same proof invocation, generated work and proof count
  extracted from `Run.phases`. The comparison includes the observed
  libraries, report paths and topology. `PreparedTask` fixes original
  units, configuration, six selected support sources and proof/build
  commands. I checked the task arm and failure path against the native
  driver, including package assessment and ALI before Main, runtime
  reports, source comparisons and the publication request.
* The earlier ALI and capacity findings are resolved. `StaticTaskAli*`,
  `StaticTaskGraphSource`, `StaticTaskBoundSource` and `StaticTaskWidths`
  connect bounded reads, section transitions and final coverage to the
  supported printed layout. Early GG and short D rows fail. Both phases
  of both units, release, specification digest, paths, stem, direct
  before locking order and separate worker instance/call/lock rows are
  accounted for. Width and inventory guards derive from accepted spans.
* The earlier policy finding is resolved. `StaticTaskPolicySource`,
  `StaticTaskDispatch`, `StaticTaskReferences`, `StaticTaskClaims` and
  `StaticTaskProjection` cover the shared selectors, both warning orders,
  duplicate rejection, exact references, targets and per-owner claims.
  An audited advisory can remove the affected action's Effects claim.
  Its callers retain their dependencies. I checked the earlier native
  review repairs in the audit and controls, including escaped Why names,
  multiline locations, check versus assumption, literal types, deep JSON
  and long package names.

The delivery conclusion concerns the publication request on the documented
producer domain. It depends on faithful generation, legitimate elimination,
bounded solver completion, verified support libraries, stable observations,
producer layout and distinct expanded owners. Common raw report parsing,
SPARK checks and the independent audit retain separate roles. The Why
audit checks selected structures and witnesses. It does not reconstruct
arbitrary Why programs. Compilation must preserve initialization and each
safe step. Publication I/O and successful runtime creation, stacks,
exclusion and deployment resources remain external. The conservative
97 ≤ 97 check and Ada default base priority 48 imply no privileged OS
scheduling guarantee.

## Sample and completion scope, #551 and #554

I checked the checkpoint assignments against the six transitions in
`rosetta/assessment-static-tasks-20261215.md`. At action boundaries counts
are `(r,r)`, `(r+1,r)` or `(r,r+1)`, with corresponding part parity.
The sole pending worker repeats without work. Its peer closes the round
under the same lock. Eventual progress requires both workers to keep
completing calls. The bounded observer checks persistence for one second,
empty streams and the Linux environment plus worker thread count, then
stops and reaps the process. It cannot establish scheduling progress.
The stage snapshot and generated mapping agree on Stage 1
`static-protected-task-loops`. Broad `tasking` remains outside support.
The recorded render comparison at `1bf395a86b` covered 1,784 files and
the sample and Rosetta inputs are unchanged at the reviewed target.

For the closing record I recommend making the reasons for omitted forms
and links to follow-on work explicit. Static ownership excludes hierarchy,
allocation and task arrays. One lock and one call bound the sites and
avoid cross-call values and extra local control. Entries and barriers,
clock and delay, and integrated runtime, output and priority work belong
to #419, #420 and #421 respectively. #422 tracks the Jorvik reassessment.
Keep #418 open through the owner's merge decision and delivery to main.

## Evidence and review accounting

I inspected the lead's focused Linux Lean log ending 06:03:49 UTC with
265,912 declarations audited, and the nine focused native records in
`native-confirmation.log`. The shared native run
`20261215T020744-7518ff317c36` reports 326 entities, 442 flow checks and
4,172 proof checks. The Task_Main file mismatch reflects later changes
elsewhere in its containing file. The inventory compares the unchanged
helper and separately covers Inspect_Tasks. These are focused records.
Complete audits, regressions, original-unit sample runs and applicability
to the final delivery inputs require the lead's evidence.

I ran no builds, tests or proofs and changed only this review record.
The selected reviewer was GPT-6.3 Astra at Max. Independent runtime
confirmation, token counts and cost were unavailable.
Review interval on 2026-12-15 was 06:04:36–06:11:13 UTC, 397 seconds elapsed.
