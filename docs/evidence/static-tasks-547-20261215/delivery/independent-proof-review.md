# Independent proof and source review of #418

**Disposition on 2026-12-15.** Keep #548 and #550 open for correspondence
repairs. I found no new counterexample to the #549 finite-prefix invariant
or the #543 F3 exclusion. The current proofs do not establish that every
accepted native task reading reaches the modeled publication stage with
the evidence of its own proof invocation.

I reviewed the uncommitted files in `tmp/static-task-prefix-418` over
`8bf53b26d97af330e944c2fc67ccdd5de4ed827e`. The driver, application
metadata spec, library reports body and both static task evidence and
reports units matched `301a5752ac25d75eab6212f55244a8dad95f4911` byte
for byte. The staged `inspect-native` change affected tactics only. This
extends the earlier admission review on the bounded one- or two-worker
grammar. File references below are relative to `proof/Silver` or `src`.

## Findings

1. **High — ALI input discrepancy inside the declared producer domain.**
   Insert the ASCII line `D` or `GG EK_TASK_INSTANCE bogusTK bogus 1`
   before `QQ` in both copies of an otherwise valid ALI.
   `StaticTaskAli.lean:39–60,86–99` filters the line through
   `ProtectedAliHeader.visible`. A one-field dependency has no matching
   filename, and the finite filter omits this graph kind. The same
   `Printed.sections`, graph and accepted result still work.
   `silver_static_task_evidence.adb:163–181` rejects either line. This
   is a mismatch in the proof's domain. I have no evidence GNAT emits
   these lines. Retain every premature GG and every short D in the
   task header check, or use #417's independent `HeaderNote` and
   `Decorated` format and prove erasure. Add both controls.

   More generally, `StaticTaskGraphSource.lean:85–121,147–539` shares
   file selectors and worker patterns with the rendering, but
   `Call.invoke` goes directly to `Graph.read`, and `calls` reduces by
   reflexivity. The rendered parser's byte loop, section transitions,
   bounded words and final array census need a refinement argument on the
   supported producer domain. Compare `ProtectedAliNative.refines`.

2. **High — Direct protected calls lack a physical reader comparison.**
   `StaticTaskInspectNative.lean:235–275,347` and
   `StaticTaskInspectSource.lean:160–178,298–325` compare the typed
   sequence with `inspect` using the same abstract context. Both use
   `Specification.read` and `BodyFrame.readBody` with modeled completion
   calls. #417's `ScalarWorkerPackageUnit.selected_equal` and
   `ProtectedPhysicalUnitDomains.initial` require a successful finite
   `Specification.readPackage`. That reader rejects the task suffix.
   Instantiate the source libraries as in `ProtectedCurrentSourceSafety`.
   Reuse `ProtectedPhysicalComponents.component_execution` at entry and
   compare the direct protected body on its reached frame, including
   rejection. `ProtectedPhysicalUnit.lean:38–59` needs an inner completion
   prefix. `StaticTaskSourceSafety.lean:172–245` supplies much of it for
   successful readings. `DeclarationHistory.nonempty_bounds` also works
   before final acceptance. Use `PackedApplication.analyze` for the
   preceding finite answer.

3. **High — The observation is independent of the proof invocation.**
   `StaticTaskDelivery.lean:27–39` accepts an observation indexed by job and
   worker list. `Run.phases` can supply a different generated output or
   proof step count for that job. The observed library names are supplied
   as `job.libraries` and proved equal by reflexivity. Follow
   `ProtectedObserved.lean:117–163`. Extract the proof witness from
   `Run.phases`, obtain its issued packet indexed by job, output and proof
   steps, check its observed library identities and report paths, and use
   that packet for the same route. Connect this result to the successful
   inspection and finite decline in `StaticTaskToolDriver.automatic`.

4. **High — Producer premises absorb Silver decisions.**
   `StaticTaskProjection.lean:29–105` assumes a combined path and
   inventory success bit, `Ali.Capacities`, and an unrestricted common
   policy success bit. Separate external path and I/O success from
   `Bound_Inventory` and `Task_Reports.Valid`. Derive the latter and the
   ALI word widths from accepted spans, metadata and worker order.
   `Graph.consume` compares unbounded names. Ada `Matches` rejects words
   exceeding 4,112 bytes. The #547 capacity ledger supports the bound.

   The normalized warning mask is independent of any flow rows. Setting
   it alone can remove an action's Effects claim, while Ada computes it
   from the actual flow list at `silver_library_reports.adb:2881–2907`.
   `Printed` gives the claim census and premises of `Policy.Accepted`
   directly. `StaticTaskPolicySource` pins source windows and shares
   witness and slot operands. It lacks a comparison of the native
   claim and target scans to that predicate. Derive the warning mask from
   audited owners and prove the normalized freshness, insertion, completion
   and reference checks. The raw/string policy comparison remains a
   separate SPARK obligation.

## What the reviewed arguments cover

The packed equations preserve all three originals and independent charge
calls. Traversal requires the full suffix and footer. The inventory supplies
the same ordered owners and targets for calls, checks and action execution.
The model covers shared targets, no Main acquisitions, no getters or
copy-back, safe prefixes, waiting and continued progress availability
after Main returns. The driver retains finite precedence, checks the package
before assessment and stops before Main, Build and Publish on failure.
Projected witnesses distinguish both worker checks for each ordinal.

External assumptions still include the documented worker interpretations
and contracts, authentic producer output, faithful generation and legitimate
elimination, bounded solver completion, stable file observations, compilation
preservation and runtime resources and exclusion. The trace ends at the
publication request. It supplies no fairness or deadline guarantee.

This was a source review only. I ran no proof, build or test and changed
only this report. Runtime model, effort, full elapsed time, tokens and cost
were unavailable to me.
