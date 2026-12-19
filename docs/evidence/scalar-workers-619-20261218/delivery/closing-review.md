# Independent closing review of scalar worker computation

**No remaining blocker for a reviewed PR.** I reviewed the final
integration of #615–620 and #640. The 2026-12-18 authorization in
`docs/session-memory.md` leaves the merge decision with the owner.

| Review input | Commit |
| --- | --- |
| Main comparison base | `413c67120b9a02e756dd60e577aadb5f03241403` |
| Verified implementation | `225b10334be832597c8603ca6a8d547a2bd0c88c` |
| Delivery and evidence target | `d30b350b7370043dd7b84703a8b19e778e2ea5da` |

I found one minor wording error at the delivery target.
`rosetta/assessment-scalar-workers-20261219.md` line 7 described
Decode as private. Its declaration is in the visible package
specification at `samples/scalar_worker/protected_example.ads` line 12.
The local values are private to the computing worker. I inspected
the lead's one-line correction to “an ordinary package function”
against the delivery target. The corrected file has SHA-256
`ff65e6a6397dcdf948c04e1430c458a0c7e7056a231793e0435b21ed0294205a`.
This resolves the finding and changes no measured input.

## Repairs and correspondence

* At `ca2928d74ecdef38e07fa70d57238d3f7bbb7e51`,
  `src/silver_library_reports.adb` lines 2167–2186 add a Static
  postcondition. The existing lookup still checks the computing
  worker and the actual declaration point in the package body.
  Every return is Checks, Request_Witness or Candidate_Witness.
  There is no new precondition. The executable and policy use the
  same lookup at lines 2277 and 2309. I compared the matching rendering
  and both sets of 30 copied intervals in
  `proof/Silver/StaticTaskPolicySource.lean`. Twelve intervals retain
  their offsets and 18 move by 94 bytes. Every copied interval retains
  its contents. Only the rendered local section changed. Diagnostic_Message
  remains inside the explicitly rendered input section.
* The [focused results](slot-focused.json) cover the lookup and both
  callers. I checked the retained full compiler SPARK report directly.
  The postconditions at lines 2169 and 2305 and assertion at 6173
  are proved. The earlier two failures remain recorded.
* I independently compared the lexical sequence of the complete
  `src/silver_output_profile.adb` with the generated output certificate
  and all 13 reviewed chunks. All 127,872 tokens agree in order.
  The last chunk now includes the signature and action guards, the
  scalar inspector and the dispatch on three protected operations.
  `OutputSourceBridge.lean` lines 119–130 retain the full kernel
  equality. `StaticTaskInspectChecks.lean` lines 41–71 additionally
  check the inspector and scalar helper bodies. The [bridge](bridge-check-verified.json),
  [protected extraction](protected-shape-verified.json) and
  [consumer](shape-consumers-verified.json) receipts all match their
  managed logs and successful terminal events.

## Scope of the argument

I followed the [prior dispositions](findings.md) into the final integration.
Lean files below are in `proof/Silver/`.

* `ScalarWorkerSourceDelivery.lean` lines 28–95 retain finite analysis
  first, earlier task successes in both directions and the rejection
  case. The successful scalar case ties the same physical reading,
  original units and worker inventory to the selected job. Both orders
  have one feeder call and computing calls 2, 4 and 3 in sequence.
  The shared 4,096-byte and 63-operator limits and task configuration
  are unchanged. The [capacity calculation](../capacity.md) distinguishes
  the 88,866,543-byte projected application report from raw reports,
  prover resources and runtime storage.
* `ScalarWorkerDuties.lean` and `ScalarWorkerPipeline.lean` keep the
  input domain of the function independent of feeder values. Each
  original occurrence requires a refinement or sound elimination.
  The 21 structural duties are retained by permutation. The generated
  ceiling comparison is 97 ≤ 97. Acquisition separately uses the
  logical priorities 48 and 97. The execution argument allows a queued
  caller to copy its result and compute before the servicing task
  unlocks. Publication requires fresh acquisition. Finite-prefix safety
  leaves scheduling and eventual service open.
* `ScalarWorkerDriver.lean`, `ScalarWorkerPublication.lean` and
  `ScalarWorkerDelivery.lean` require the package, assessment of
  both ALI pairs, Main and matching fixed libraries for publication.
  The direct-call set in the ALI is unordered. The separate Why
  comparison checks source order and private operands. The owner and
  advisory repairs retain exact input declarations, rule and message
  selection, distinct helper and task owners, and required positive
  flow witnesses. Warnings cannot replace those witnesses.
* The [trusted boundary](../../../trusted-boundary.md#scalar-worker-boundary)
  correctly retains faithful original generation, common decoding,
  formula and coordinate pairing, bounded tool completion, stable
  files, compilation, runtime synchronization and sufficient storage.
  Equal ALI phase bytes and the specification checksum alone cannot
  authenticate a body. The separate multisets cannot establish every
  formula-to-location pairing. The physical witness and uniqueness
  questions remain scoped to #542.

## Applicability on Linux x86-64

I compared all 149 [managed entries](scalar-runs.json) with their
journal starts, CPU assignments and outcomes. The later integration
and delivery changes intersect none of the 3,518 tracked inputs in
the last test receipt. I rehashed those tracked files, checked the
159 native and Lean overlaps and the 168 native and test overlaps,
and found no discrepancy.

* [Full compiler proof](native-full-inventory.json)
  `20261219T053055-339780a7c130` and build
  `20261219T014302-9d45cb16eed3` agree on 2,770 inputs and 12 tools.
  All 87 retained report hashes agree with the proof provenance
  and inventory. The inventory records 2,535 flow and 21,807 proof
  checks. Individual unsuccessful solver attempts receive no credit.
* [Focused Lean](lean-focused-verified.json) and [complete Lean](lean-complete-verified.json)
  receipts match the journal and log hashes. Run
  `20261219T070511-46b03ee294f9` lists exactly the 3,126 tracked
  project modules. Its fresh audit covered 302,373 declarations with
  only propext, Classical.choice and Quot.sound. These builds reused
  checked objects. No separate kernel replay is claimed.
* I compared the [five regression selections](regression-verified.json)
  with the actual method IDs and passing counts in each terminal log.
  Crediting each method to its last passing selection yields 856, 124,
  2, 137 and 17 distinct results, totaling 1,136. The final selection
  covers the [shape review](review-regression-shape.md) gap. The
  complete suite and affected reruns satisfy the documented reuse rule.
* I rehashed all 52 distinct replay payloads and both retained
  [production workspaces](integrated-products.json) against the listed
  files. Each order preserves the original units, both ALI phase pairs,
  the helper termination and three initialization witnesses, and 174
  proved Why3 goal nodes. The six units per order have 23 flow and 52
  proof checks. The observer checks one second of silent execution,
  three threads and external termination. The example theorem concerns
  internal behavior. Neither implies fairness or an interactive
  command loop. The roadmap and #640 correctly leave all three wider
  Rosetta tasks incomplete.

## Review record

The selected review setting was GPT-6.3 Astra Max. Independent runtime
confirmation of the serving model and effort, token usage and billed
cost were unavailable to this reviewer. Read-only inspection used
guest CPU 1. I launched no build, application, test or proof. Native
validation time for this review was zero. This review adds no macOS
or hosted CI result.

Inspection ran from 17:31:17 to 17:36:11 UTC on 2026-12-19, about
294 seconds elapsed.
