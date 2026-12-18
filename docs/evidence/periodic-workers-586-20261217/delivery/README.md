# Periodic worker verification on Linux x86-64

[PR #593](https://github.com/berkeleynerd/silver/pull/593) ·
[Language](../../../../language.md#periodic-worker-and-absolute-delay) ·
[Sample](../../../../samples/periodic_worker/) ·
[Assurance](../../../assurance.md#periodic-worker)

The implementation is [`62116a8ac0`](https://github.com/berkeleynerd/silver/tree/62116a8ac03357dec7e356ad843c451a5a9565a6)
against [`41843ea1b7`](https://github.com/berkeleynerd/silver/tree/41843ea1b70f489bac6294a0186ce6b3fb9e9937).
A single worker advances its absolute deadline, waits outside the lock
and calls a parameterless protected procedure. Overdue periods keep
their original deadlines. At the guard limit the worker can consume
CPU indefinitely without another wait or signal. The assurance claim
excludes deadlines, dispatch guarantees and fairness.

The [independent closing review](final-review.md) on December 18
found no remaining blocker for this scope. It matched the evidence at
[`1fac4d0948`](https://github.com/berkeleynerd/silver/commit/1fac4d09483dd5c2b40a86ef9f360b926140c45d)
to the implementation above. The owner retains the merge decision.

## Coverage of #420

| Issue | Evidence |
| --- | --- |
| [#586](https://github.com/berkeleynerd/silver/issues/586) | [GNAT and clock qualification](../README.md), [timing review](../timing-review.md), original programs, compiled sample and controlled waits. |
| [#587](https://github.com/berkeleynerd/silver/issues/587) | [Original task reader](../../../../src/silver_static_tasks.adb), [physical inspection](../../../../proof/Silver/StaticTaskPhysical.lean) and [focused verification](focused.md). The original three units determine the period and five arithmetic sites. |
| [#588](https://github.com/berkeleynerd/silver/issues/588) | [Time bounds](../../../../proof/Silver/PeriodicTime.lean), [wait implementation](../../../../proof/Silver/PeriodicRuntime.lean) and [history](../../../../proof/Silver/PeriodicHistory.lean). The recurrence covers arbitrary finite prefixes, including catch-up and permanent exhaustion. |
| [#589](https://github.com/berkeleynerd/silver/issues/589) | [Obligations](../../../../proof/Silver/PeriodicObligations.lean), [ALI rows](../../../../proof/Silver/PeriodicAliScan.lean), [witnesses](../../../../proof/Silver/PeriodicWitness.lean), [capacity](../capacity.md) and [physical delivery](../../../../proof/Silver/PeriodicDelivery.lean). |
| [#590](https://github.com/berkeleynerd/silver/issues/590) | The complete audits below, [regression review](regression-review.md) and [implementation review](implementation-review.md). |
| [#592](https://github.com/berkeleynerd/silver/issues/592) | [Eleven Rosetta reassessments](../../../../rosetta/assessment-periodic-workers-20261217.md) and [18 board positions](all-stages-420.json). Rendering a temporary archive reproduced all 7,780 files in the listing and tree. No task advanced. |

## Production observations

The [original sample](../product.json) came from `06744235e4`.
The repaired compiler built the unmodified sample again in
`20261217T153141-6744587e3a67`. The [new product](product.json)
has the same executable, protected object, source snapshots, project,
binder specification and configuration. Its ALIs and proof reports
were regenerated. The [new audit](production-verified.json) checked
all 26 product digests and 98 decompressed blobs, then accepted 19
flow and 54 proof checks across six units. The external observer saw
twelve Boolean changes in 595 readings on the new build and twelve in
600 readings on the earlier build. Each observation ended by stopping
the child process.

The separate controlled replay `20261217T020309-de2091918965`
reproduced the twelve service histories using the same executable.
The test libraries had different digests and compiler RPATHs after
relocation. The fixture source matched. Synthetic clock and wait
responses exercise the linked paths without establishing the kernel
contract. The [trusted boundary](../../../trusted-boundary.md#clock-and-absolute-waits)
identifies the required clock, service and scheduling premises.
Normalized Linux samples are nonnegative. The arithmetic model covers
signed values without asserting every abstract schedule is realizable.
The inherited [#542 limitation](https://github.com/berkeleynerd/silver/issues/542)
on physical witnesses remains. The delivery result reaches a publication
request and makes no guarantee of external I/O success or macOS behavior.

## Native compiler proof

Build `20261217T164959-2df2e32057f9` and forced full verification
`20261217T165059-41f14b852193` recorded the same 2,764 inputs
and 12 tools. [Input comparison](input-comparison.json) checked
3,431 tracked files against Git and all 159 inputs
shared between native and Lean validation. The separate regression
build matched apart from two generated path bindings and the Alire
index timestamp. The two installations have distinct compiler paths.

The [full inventory](native-full-inventory.json) covers 87
report files and 85 units. All 24,040 checks passed across 1,576
entities, including 2,474 flow and 21,566 proof checks. It records 18 imported and 62
vendor specification entities. Source inputs, proof provenance,
retained and live reports, SARIF and the managed audit agreed. All
68,287 solver groups had a valid result. The 11 individual
limit records remain in the inventory. An individual solver can stop
after a peer succeeds. Solver timings can include cached results.
The six [focused selections](focused.md) matched the integrated sites
and owners for 554 flow checks and 4,549 proof checks.

This was a warm run using CVC5, Z3 and Alt-Ergo with 60 seconds and
4,000 MiB per solver. It used 3 workers on CPUs 0, 1, 7.
The [initial cache](cache-seed.json) contained 392,129 solver entries
and 357 session and shape pairs from the verified #419 repair under
the same policy, tools and lock. The [first full proof](first-full-failed.json)
left the `Read_Form` postcondition unproved. The [repair](focused.md#read_form-repair)
changed only one of the native inputs. We preserved the failed run,
kept the entire solver cache and copied [all session pairs](repair-session-seed.json),
including the failed one, into a fresh proof directory. No reports or
work orders were copied. The [comparison](session-comparison.json) covers
1,199 current work orders and 704 sessions. The comparison found 0 new pairs, 311 rewritten pairs and 393 unchanged pairs.
All 54,184 goal nodes, including intermediate ones, carry the proved
flag. These counts do not measure cache hits or additional obligations.

## Complete Lean audit

The [focused run](lean-focused-verified.json) covered all 61 changed
targets under `proof/Silver/` and four related source checks.
[Complete run](lean-complete-verified.json) `20261217T190734-a7f5c20fc497` used
Lean 4.34.1 with 3 Lake workers and 3 threads
per process on CPUs 4, 5, 6 with 24,576 MiB per process.
The rehashed incremental build took 88.345 seconds and the fresh
axiom audit took 11.415 seconds. This used the ordinary imported
artifacts without a clean build or a second kernel replay.

All 3,048 project modules, including 74 periodic and static
task modules, were audited. The 295,137 declarations used only
`propext`, `Classical.choice` and `Quot.sound` as foundations. The checks
covered 3,164 shared inputs, 3,050 workspace inputs,
18,280 compiled artifacts and the pinned tools. The shared inputs
matched the focused run. All workspace inputs matched their checked-in
counterparts and the test inventory.

## Regression and review

The [fresh full suite](regression-final.json) at `62116a8ac0` passed
all 1,116 methods with the pinned Lean tools installed, including
the 104-sample manifest and the new ALI control. No test was skipped.
The [independent review](regression-review.md) checked the complete
method census, fixture identities, build inputs and tool bindings.
The original regression at `06744235e4` had eight skips and preceded
the ALI mutation test. Its [reconciliation](previous-regression-review.md)
through `e29c5d2de1` is historical. No passes from that run were needed
for this result. Wrapper receipts preserve the 65,536 KiB Linux soft
stack. Paths in inventories use checkout and run labels.

The [report review](../policy-review.md) led to the [mixed-reference
proof](mixed-review.md) and both checker repairs. The
[implementation review](implementation-review.md) includes the later
proof that seven witness scans apply to one ordered list.
[Finding dispositions](../../../periodic-workers.md#review-and-validation)
cover #594–598. The [independent repair review](repair-review.md)
checks the `Read_Form` change. The [remaining limits](../../../periodic-workers.md#scope-beyond-this-example)
keep the mailbox combination and Jorvik assessment separate.

## Timing and review scope

The [Linux run inventory](runs.json) records 102 managed invocations,
69 successful and 33 failed. Native execution took
33,301.903 seconds and the report audit 9.362 seconds.
The managed full run spanned 2026-12-17 16:51:10 to 2026-12-18 02:06:34 UTC.
The native, Lean and
regression runs overlapped. Peak reservation was eight workers and
the concurrent CPU masks were disjoint.

The unguarded application control failed the range check as expected.
The body selector failed coverage. The initial periodic tests needed
two fixture corrections, then all eight passed. The first controlled
experiment lacked the toolchain. A further reservation request failed
before journaling and is outside the count. The inventory includes
27 failed Lean iterations. Early interface experiments
used the prior output profile. Only the successful current-input
checks support the integrated result.

The first complete native attempt ran for 45,805 seconds before
reporting the missed postcondition. The [focused repair](focused.md#read_form-repair)
changed the input before the next full run. The second run retained
the solver policy and included the same failed session in its starting state.

The lead integrated the work and checked validation and provenance.
Attributable lead usage and runtime settings were unavailable.
The table records AgentsView model identifiers, selected effort where
known, session duration including waiting, reported output tokens and
estimated USD at model prices. These estimates supplement the
contemporaneous review notes. Backend settings and actual billing
were unavailable for independent verification.

| Subthread | Model | Selected effort | Seconds | Output tokens | Estimated USD | Scope and outcome |
| --- | --- | --- | ---: | ---: | ---: | --- |
| `clock_boundary` | `gpt-6.3-astra` | Max | 2,108 | 65,399 | 14.51 | Both ALI phases and the task graph |
| `clock_semantics` | `gpt-6.3-astra` | Max | 1,948 | 58,299 | 14.50 | Deadline bounds and timed execution |
| `clock_reader` | `gpt-6.3-astra` | Max | 5,912 | 98,150 | 28.98 | Original reader and output certificates |
| `clock_planning` | `gpt-6.2-sol` | Extra High | 426 | 17,106 | 0.65 | Eleven Rosetta assessments and rendering |
| `clock_safety_review` | `gpt-6.3-astra` | Max | 407 | 13,141 | 3.72 | Clock service assumptions and signed-domain limits |
| `clock_semantics_join` | `gpt-6.3-astra` | Max | 1,670 | 34,423 | 9.01 | Delivery joins and mixed reference proof |
| `clock_capacity` | `gpt-6.3-astra` | Unavailable | 586 | 20,605 | 5.97 | Report capacity analysis |
| `clock_policy_review` | `gpt-6.3-astra` | Max | 482 | 13,928 | 5.28 | Combined-list proof and two checker findings |
| `clock_regression` | `gpt-6.2-sol` | Extra High | 62,951 | 69,465 | 3.56 | Final method and fixture applicability |
| `clock_reference_review` | `gpt-6.3-astra` | Max | 606 | 6,172 | 1.82 | Independent review of the #594 repair |
| `clock_delivery_review` | `gpt-6.3-astra` | Max | 1,259 | 16,749 | 5.33 | Implementation review and #597 reinspection |
| `clock_witness` | `gpt-6.3-astra` | Max | 727 | 18,326 | 3.04 | Seven-scan equivalence for #597 |
| `clock_run_inventory` | `gpt-6.2-sol` | Extra High | 43,804 | 24,435 | 0.91 | Journal selection and reservation checks |
| `clock_form_diagnosis` | `gpt-6.3-astra` | Max | 600 | 19,209 | 3.88 | Read_Form timeout and proposed equality |
| `clock_repair_review` | `gpt-6.3-astra` | Max | 371 | 13,542 | 2.16 | Independent review of #598 and its source certificates |
| `clock_final_review` | `gpt-6.3-astra` | Max | ≥384 | 3,642 | 1.31 | Independent verification of the final Linux evidence and remaining scope |

The closing review lasted at least 384 seconds. Its usage figures are partial,
through 02:10:54 UTC on December 18.
