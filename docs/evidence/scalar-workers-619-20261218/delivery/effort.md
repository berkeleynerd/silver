# Verification and review effort

[Delivery](README.md) · [Managed runs](scalar-runs.json) · [Findings](findings.md)

## Linux execution

The managed journal covers 149 invocations from 2026-12-18 23:34:44
through 2026-12-19 17:28:02 UTC. The elapsed interval was
64,397.9 seconds. The durations below include preparation, execution
and recording, including failed and interrupted attempts. Several jobs
overlap. All recorded concurrent reservations fit eight CPUs with
disjoint affinity masks. Solver execution, Lean checking, review and
wall time measure different work.

| Managed command | Passed | Failed | Interrupted | Total managed seconds |
| --- | ---: | ---: | ---: | ---: |
| build | 13 | 0 | 0 | 454.9 |
| lean | 37 | 46 | 6 | 42,089.2 |
| prove | 17 | 2 | 1 | 67,330.7 |
| test | 8 | 1 | 1 | 15,698.3 |
| tool-env | 0 | 3 | 0 | 35.5 |
| tool-gnatprove | 2 | 0 | 0 | 111.4 |
| tool-gprbuild | 1 | 0 | 0 | 46.6 |
| tool-lean-diagnostic | 1 | 2 | 0 | 393.9 |
| tool-python3 | 5 | 3 | 0 | 309.5 |

The initial report pass exposed two unresolved checks. The three
[focused contract checks](slot-focused.json) and a complete unit
pass superseded it. A missing source shape invalidated the first combined
Lean build. Checking its two inserted sequences and preserving unrelated
objects avoided rebuilding the eight certificate chunks. The
[regression account](regression.md) identifies which results remain
applicable. Failed exploratory invocations and interrupted runs have
no completion credit.

## Team

The table uses AgentsView activity records for the lead and direct
subthreads since 2026-12-18 23:15 UTC. It excludes the separate research
planning fork. Seconds measure first to last observed activity per
session and can include waiting and gaps between assignments. The recorded
model identifies the family in the archive. Effort is the assignment
where known. Actual serving revisions, runtime effort confirmation
and billed charges were unavailable. Estimated USD uses recorded model
prices. Output tokens and estimated costs can be incomplete if capture
lags or a session has no matching usage record.

| Assignment | Recorded model | Selected effort | Seconds | Output tokens | Estimated USD | Scope |
| --- | --- | --- | ---: | ---: | ---: | --- |
| `lead` | gpt-6.3-astra | unconfirmed | 64,985 | 337,583 | 97.40 | Integrate the feature, reconcile evidence and repair the native contracts and source equality |
| `worker_reports` | gpt-6.3-astra | Max | 4,436 | 156,574 | 42.65 | Connect graph and report checks to the original producer and policy |
| `worker_reader` | gpt-6.3-astra | Max | 4,887 | 158,862 | 39.23 | Bind both role orders, layout, metadata and physical reading |
| `worker_semantics` | gpt-6.3-astra | Max | 3,342 | 117,463 | 33.00 | Qualify the runtime, prove finite executions and preserve earlier forms |
| `worker_rosetta` | gpt-6.2-sol | Extra High | 368 | 13,588 | 0.46 | Record the construct and three incomplete task mappings |
| `review_native615` | gpt-6.3-astra | Max | 928 | 22,684 | 7.95 | Identify audit, capacity and evidence gaps and check repairs |
| `review_execution615` | gpt-6.3-astra | Max | 314 | 11,931 | 4.82 | Compare entry service, publication and the generated ceiling duty |
| `report_correspondence615` | gpt-6.3-astra | Max | 313 | 11,246 | 4.78 | Identify the unchecked diagnostic selector and owner uniqueness premise |
| `owner_names615` | gpt-6.3-astra | Max | 534 | 15,773 | 4.88 | Derive distinct ALI owner names from binding and spelling rules |
| `regression_applicability615` | gpt-6.3-astra | Extra High | 222 | 8,324 | 1.56 | Check discovery and identify shared fixtures requiring fresh tests |
| `physical_review615` | gpt-6.3-astra | Max | 194 | 6,850 | 3.25 | Check physical binding and correct the initializer wording |
| `disposition_review615` | gpt-6.3-astra | Max | 328 | 12,340 | 4.52 | Reconcile the first proof, audit and report repairs |
| `driver_reuse615` | gpt-6.3-astra | Extra High | 197 | 7,934 | 1.18 | Trace the driver comment and checked renderer into tests |
| `initialization_diagnosis` | gpt-6.3-astra | Max | 204 | 7,337 | 1.61 | Identify the split between expanded and abstract slot calls |
| `slot_regression_review` | gpt-6.3-astra | Extra High | 6,700 | 17,947 | 3.60 | Check the contract change and later proof input against the final test inventory |
| `findings_inventory615` | gpt-6.2-sol | High | 317 | 13,634 | 0.47 | Consolidate the original eleven findings and dispositions |
| `shape_correspondence615` | gpt-6.3-astra | Max | 181 | 6,854 | 1.76 | Check both token insertions and the semantic interpretation |
| `handoff_inventory615` | gpt-6.2-sol | Extra High | 194 | 8,462 | 0.31 | Review the roadmap handoff against existing measurements |
| `closing615` | gpt-6.3-astra | Max | 181 | 5,643 | 1.96 | Review the exact implementation and assembled delivery evidence |

Last observed activity in this extract was 2026-12-19 17:34:14 UTC.
The 19 recorded sessions account for 941,029 output tokens
and an estimated USD 255.38 over the observed interval.
The contemporaneous reviews retain their own timing and measurement limits.

The table uses the latest available observation for each session.
The last extract omitted the lead, so the lead row retains the earlier
observation through 17:20:04 UTC. The closing reviewer’s archive entry
ends at 17:34:14 UTC, before the [review](closing-review.md) finished
at 17:36:11 UTC. These partial totals exclude the unrecorded intervals
and subsequent publication work.
