# Integrated periodic mailbox on Linux x86-64

[Language](../../../../language.md#periodic-worker-and-absolute-delay) ·
[Sample](../../../../samples/periodic_mailbox/) ·
[Assurance](../../../assurance.md#periodic-worker) ·
[Trusted boundary](../../../trusted-boundary.md#periodic-mailbox)

The implementation at [`d34b71aa4a`](https://github.com/berkeleynerd/silver/tree/d34b71aa4ae70f0bbc3d3b76a5835f05bf783171)
extends [`7f67ebc12e`](https://github.com/berkeleynerd/silver/tree/7f67ebc12e7cb839214ea8b3e1eb789238be0601)
with a timed producer and one waiting caller. Both task orders use
the same three original units and shared 4,096-byte limit. The consumer
can queue before the producer samples the clock. When a signal opens
the barrier for a queued call, the producer serves that call under the
lock before it can rearm. This entry visit belongs to the consumer.
Signals can coalesce, and exhaustion can leave a caller queued forever.

The [independent closing review](closing-review.md) confirmed the
implementation and evidence at [`c9b150d0ae`](https://github.com/berkeleynerd/silver/commit/c9b150d0ae16a3a95e9c38ca5338abe96778c94f).
Both findings below are resolved in this delivery. The owner retains
the merge decision.

## Scope of #421

| Issue | Result |
| --- | --- |
| [#602](https://github.com/berkeleynerd/silver/issues/602) | [Probes](../README.md), [runtime](../runtime.md), [capacity](../capacity.md) and [Silver builds](product.md) for both declaration orders. |
| [#603](https://github.com/berkeleynerd/silver/issues/603) | [Recognition](../../../../src/silver_static_tasks.adb) and [correspondence](../../../../proof/Silver/PeriodicSource.lean) assign the original period and five sites to the unique procedure caller. |
| [#604](https://github.com/berkeleynerd/silver/issues/604) | [History](../../../../proof/Silver/PeriodicHistory.lean) and [service](../../../../proof/Silver/PeriodicMailbox.lean) account for arbitrary finite schedules, delay outside the lock, contention and permanent exhaustion. |
| [#605](https://github.com/berkeleynerd/silver/issues/605) | [Synchronization](../../../../proof/Silver/StaticTaskWidths.lean), [obligations](../../../../proof/Silver/PeriodicObligations.lean) and [delivery](../../../../proof/Silver/PeriodicDelivery.lean) cover both workers and protected operations. The ordinary singleton and untimed forms remain available. |
| [#606](https://github.com/berkeleynerd/silver/issues/606) | [Focused checks](focused.md), complete checks below, independent review and [Rosetta assessment](../../../../rosetta/assessment-periodic-mailbox-20261218.md). Events still needs a separate manual reset. No task advances a stage. |

The [runtime review](independent-runtime-review.md) compared both linked
programs with the probes, including the binder, entry queue, clock paths,
library identities, proof reports and stack requests. Each order passed
19 flow and 57 proof checks. Each one-second observation found a silent
three-thread process and ended with external termination. Neither
observation establishes message receipt, fairness or a deadline.
Thread creation, adequate storage, truthful producer output and clock
and synchronization services retain their documented assumptions.
The delivery theorem reaches a publication request. This record makes
no macOS or successful external I/O claim.

## Findings and repairs

For [#608](https://github.com/berkeleynerd/silver/issues/608), the
[native review](independent-native-review.md) reproduced aliases
between Why identifiers in different work orders. Commit `457af51db8`
checks identity across the package while preserving repeated appearances
of the same scalar term. All eight altered cases were rejected. The
[second finding](https://github.com/berkeleynerd/silver/issues/609)
identified a missing connection from the waiting worker's
original claim arrays to the delivery theorem. Commit `646bf34ff0`
retains the owner and predicate for each list. It recovers both peer
lists and rules out clock references there. The [execution review](independent-execution-review.md)
checked source selection, attribution of service, exhaustion and the
connection to discharge on the integrated revision.

The [correspondence review](independent-correspondence-review.md)
followed the selected declaration slot through both ALI phases and the
issued observation. It confirmed the peer-list repair for both orders.
Authentic decoded observations, producer identity and the physical reader
premises remain explicit. [#542](https://github.com/berkeleynerd/silver/issues/542)
tracks the separate closed physical witness and uniqueness questions.

## Complete Lean check

[Lean 4.34.1](lean-complete-verified.json) checked all 3,049 project
modules and audited 295,596 declarations. Only `propext`,
`Classical.choice` and `Quot.sound` occurred as foundations. The
independent import traversal from `Silver.Audit` reached the entire
tracked module set. The [input comparison](input-comparison.json)
matched all 3,165 shared inputs and 3,051 workspace inputs, including
the generated certificates. The artifact inventory covered 18,286 files.

The standard incremental check `20261218T152737-20cfbaacc573` passed.
The receipt checker expected the optional detailed log and object
digests. The incremental `--provenance` run
`20261218T153020-568471d82fca` reused the build and repeated the
fresh axiom audit with the same input digest. Both used three workers,
three threads per process and a 24,576 MiB per-process threshold
on CPUs 4–6. Neither check used independent kernel replay.

## Regression

The [unfiltered Linux suite](regression-verified.json) ran 1,122
methods in 12,162.161 seconds. All passed, including 43 inherited
methods, with no skips or reused passes. The manifest contains 105
samples, eight protected and five persistent. The manifest exercises
the producer-first order. A separate test compiles the consumer-first
units. Both run the linked program under the bounded observer. The
[retained products](product.md) supply the linked evidence for both
orders independently of the test workspaces.

The suite at `d34b71aa4a` used the compiler built at `9f4da2cba8`.
The intervening changes affected two Lean modules and documentation
and evidence. The native source, scripts, catalogue, tests, samples
and replay fixtures matched. The checker compared the binary digests
before and after the suite, all 3,444 managed inputs, the 3,436
tracked files, 846 replay fixtures and each terminal test result.
The first reconciliation counted four temporary run headers printed
by platform and provenance tests. The corrected checker matched the
single outer registry entry and required all four temporary entries
to be inside the exact archived test log. The test run was unchanged.

## Native compiler proof

The [full inventory](native-full-inventory.json) accounts for **24,069
checks** across 85 units and 1,581 entities. All 2,483 flow and 21,586
proof checks passed. The 87 retained reports match the live reports.
All five [focused selections](focused.md) match their full-run owners
and check sites. The audit also accounts for 18 imported entities,
62 vendor specification entities, 433 limitation notes, 6,279 trusted
math notes, seven array initialization advisories and 45 operator
reassociation advisories. All 68,346 solver groups had a valid result.
The ten individual timeouts include eight in Alt-Ergo and two in Z3.

Compiler build `20261218T130006-0f9528392692` and proof
`20261218T153153-3d02fb7df5dd` used identical digests for 2,764 inputs
and twelve tools. The [comparison](input-comparison.json) checked 159
inputs shared with Lean. The regression build shared 2,761 identical
inputs with this installation. Only checkout paths in the generated
bindings and Alire configuration, and the index update time, differed.

This forced full run used six workers on CPUs 0–1 and 4–7, CVC5, Z3
and Alt-Ergo, 60 seconds and 4,000 MiB per solver. Its private
[solver cache](cache-seed.json) started with 529,403 entries from
`62116a8ac0` under the identical policy, tools and lock. The
[session inventory](session-seed.json) records 704 session and shape
pairs. No reports or work orders were copied. The [final comparison](session-comparison.json)
checked 1,199 fresh work orders, 326 rewritten pairs and 378 unchanged
pairs. All 54,351 goal nodes, including subdivisions, were proved.
The two sessions containing only trivial goals required no external
solver. Session file changes do not measure solver cache hits.

## Cost and next assessment

The [56 managed Linux journals](mailbox-runs.json) span 12:27:29
through 16:58:50 UTC on December 18, 2026, about 4 hours 31 minutes
from the first recorded probe to the last validation result.
Earlier exploration, the cleanup interval, final reconciliation and
closing review are outside this span. The complete native run took
5,207 seconds, including 5,180 seconds in GNATprove and 10.6 seconds in
the report audit. The earlier two-worker focused library proof took
9,459 seconds. These times reflect different workspaces and cache states.
Regression overlapped both. Peak reservation was eight workers with
disjoint CPU assignments.

There were 36 successful runs, 19 failures during development and one
interrupted startup. The [probe record](../README.md) covers the shared
toolchain conflict and missing adapter. Sixteen focused Lean iterations
failed during work on reader offsets, service, ALI and the combined
projection, including name resolution and tactic diagnostics.
The remaining failures were the [initial ALI controls](focused.md) and
the [product launcher's working directory](product.md). All six native
compiler proofs succeeded. A separate receipt invocation needed CPU 5.
Correcting the affinity reused the proof output. The complete audit and
suite sections above describe the other receipt corrections.

The [configuration](../runtime.md#configuration-activation-and-priorities)
uses Jorvik with seven restrictions and sequential elaboration. The
restrictions preserve the selected Ravenscar rules while keeping the
qualified GNAT entry completion path. The [remaining limits](../../../periodic-workers.md#scope-beyond-this-example)
include one timed caller, one waiting caller, one Boolean barrier,
one queue slot and silent execution. Additional locks, timing forms,
output ownership and scheduling guarantees need separate arguments.
This increment gained zero complete Rosetta mappings. After the owner's
merge decision, [#422](https://github.com/berkeleynerd/silver/issues/422)
will assess whether additional entries, waiters, richer barriers or
relative delay justify their proof cost. Implementation remains outside
that assessment.

The table uses AgentsView session durations including waiting,
output tokens and estimated USD at model prices. Durations overlap.
Model and effort are from local turn metadata where available. The
first two investigations ended before implementation resumed.
Estimates supplement the contemporaneous review notes. Actual billing
and backend revisions were unavailable. The lead integrated and
verified the results. Its share of the longer conversation was not
measured separately.

| Subthread | Model | Effort | Seconds | Output tokens | Estimated USD | Work |
| --- | --- | --- | ---: | ---: | ---: | --- |
| `integration_semantics` | `gpt-6.3-astra` | Max | 1,617 | 1,561 | 0.61 | Early schedule and service investigation |
| `integration_evidence` | `gpt-6.3-astra` | Max | 1,632 | 644 | 0.33 | Early source and report investigation |
| `mailbox_inventory` | `gpt-6.2-sol` | Extra High | 206 | 8,780 | 0.56 | Existing integration coverage and gaps |
| `mailbox_semantics` | `gpt-6.3-astra` | Max | 1,286 | 37,304 | 8.32 | History, service, exhaustion and execution proofs |
| `mailbox_reader` | `gpt-6.3-astra` | Max | 1,238 | 40,571 | 12.34 | Original worker roles and source correspondence |
| `mailbox_ali` | `gpt-6.3-astra` | Max | 997 | 39,020 | 7.78 | Caller and synchronization records in both ALI phases |
| `mailbox_events` | `gpt-6.3-astra` | Extra High | 105 | 4,016 | 0.91 | Events scope and manual reset requirement |
| `mailbox_rosetta` | `gpt-6.2-sol` | Extra High | 297 | 11,806 | 0.39 | Rosetta assessment and render checks |
| `mailbox_runtime` | `gpt-6.3-astra` | Extra High | 503 | 20,934 | 4.76 | Configuration, storage and linked runtime paths |
| `mailbox_native_review` | `gpt-6.3-astra` | Max | 515 | 18,404 | 6.38 | Native review, Why aliases and peer claim repair |
| `mailbox_native_inventory` | `gpt-6.2-sol` | Extra High | 344 | 15,355 | 0.46 | Native inventory and receipt checker |
| `mailbox_regression_inventory` | `gpt-6.2-sol` | Extra High | 420 | 18,214 | 0.57 | Build, method census and regression checker |
| `mailbox_execution_review` | `gpt-6.3-astra` | Max | 244 | 8,213 | 3.62 | Independent source and execution review |
| `mailbox_runtime_review` | `gpt-6.3-astra` | Max | 326 | 12,958 | 2.94 | Independent runtime and capacity review |
| `mailbox_correspondence` | `gpt-6.3-astra` | Max | 186 | 6,833 | 3.55 | Composed ALI and report correspondence review |
| `mailbox_closing_review` | `gpt-6.3-astra` | Max | 337 | 12,386 | Partial | Final evidence, implementation and review dispositions |

The closing review row uses the local session counter through
17:07:01 UTC. At 17:05:15 the archive had priced 8,358 of those output
tokens along with their input and cache usage at an estimated $2.51.
