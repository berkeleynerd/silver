# Linux delivery of protected entries and Boolean barriers

[PR #576](https://github.com/berkeleynerd/silver/pull/576) · [Language](../../../../language.md#protected-entry-barriers) ·
[Mailbox](../../../../samples/static_task_mailbox/) · [Safety argument](../../../assurance.md#static-tasks-and-persistent-loops)

This record covers the initial delivery. The [#584 repair](../repair584/README.md)
supersedes its runtime selection and records the subsequent validation.

The implementation is [`6318cbf5af`](https://github.com/berkeleynerd/silver/tree/6318cbf5af2a55f43e4c69158c95f31846c9aa85) against [`9dfe91205c`](https://github.com/berkeleynerd/silver/tree/9dfe91205c1a3ceb4521c5891562d009d2c5e8f4).
The original source determines whether an entry is present, which private
Boolean guards it and which worker can call it. The other worker calls
the procedure. A closed entry can wait indefinitely. If the procedure
opens it while a caller waits, the queued action uses the updated state
before release. Its logical caller need not execute the body or resume
immediately. No fairness, eventual opening or delivery time is guaranteed.

The [independent closing review](closing-review.md) covers the
[evidence commit](https://github.com/berkeleynerd/silver/tree/4897922e31cf20fa892dd0304c182844611daf7a) and the corrected run inventory.
[Finding #583](https://github.com/berkeleynerd/silver/issues/583) concerned how the summary exported
the scope of the complete Lean run. The corrected [inventory](runs.json)
preserves `complete` as one value. All 85 scopes match the journals
after normalizing paths. The original verification receipts are unchanged.

## Coverage of #419

| Issue | Delivery and evidence |
| --- | --- |
| [#570](https://github.com/berkeleynerd/silver/issues/570) | [Producer and storage controls](../README.md), including both initial flags, a barrier that stays closed, two callers and an illegal guard. The [13 retained cases](../records.json) use 131 unique blobs. |
| [#571](https://github.com/berkeleynerd/silver/issues/571) | [Original headers and caller analysis](../admission-review.md) check the declaration and body, bare private cell and worker paths. Finite direct and wrapper calls reject entry headers. Null Main, one direct call per loop and no nested calls exclude indirect entry access and blocking under a lock. |
| [#572](https://github.com/berkeleynerd/silver/issues/572) | The [queue proof](../../../../proof/Silver/StaticTaskQueue.lean) and [histories](../../../../proof/Silver/StaticTaskHistory.lean) cover every finite prefix. The one possible caller cannot enqueue another call while suspended. [Examples](../../../../proof/Silver/StaticTaskQueueExamples.lean) include delayed resumption. |
| [#573](https://github.com/berkeleynerd/silver/issues/573) | [Producer policy](../policy-review.md), [reinspection](../policy-recheck.md), [ALI proof](../ali-proof-review.md) and [combined caller theorem](../../../../proof/Silver/StaticTaskProjection.lean#L155) connect original admission to the observed queue and worker fields in both phases. |
| [#574](https://github.com/berkeleynerd/silver/issues/574) | Integrated checks below, [independent implementation review](implementation-review.md), [regression review](regression-review.md), updated rules, catalogue, controls and capability record. |
| [#577](https://github.com/berkeleynerd/silver/issues/577) | [Rosetta reassessment](../../../../rosetta/assessment-protected-entries-20261216.md) and [17 stage positions](all-stages-419.json). Events still needs a timed signal. No additional task is complete. |

[Review dispositions](../../../protected-entries.md#review-and-tests)
cover #578–582. The generic census checks a supplied list. Uniqueness
comes from admission. The translator assumes the guard when it checks
the entry body. Silver checks action safety over the full cell domains
and derives the one-place bound independently of the queue metadata.

## Native proof and reports

Linux x86-64 build `20261216T033440-c92a5dbed85d` and forced complete
GNATprove run `20261216T033516-864e3dfe0e15` used [`25de3694f3`](https://github.com/berkeleynerd/silver/tree/25de3694f3b41c39061e9434d4565e6326bbc835).
They captured the same 2,734 inputs. Only `StaticTaskProjection.lean`
changed after that snapshot. Its hash agrees across Git, Lean and tests.
[The input comparison](input-comparison.json) matches all 12 tool digests
and 2,731 build inputs with the regression installation. The other three
files differ only in checkout prefixes and the Alire index update time.
All 159 common native and Lean inputs agree.

The [full inventory](native-full-inventory.json) records 87 report hashes,
85 units and 1,563 entities, with 2,447 flow and 21,416 proof checks.
The managed audit, retained reports, live reports, provenance, source
hashes and SARIF agree. The census includes 18 imported and
62 vendor specification entities. The inventory retains the diagnostic
classes and related locations. All 67,764 solver groups have a valid result. The 19 individual limit records remain in the inventory.
An individual solver can exhaust a limit or be interrupted after a peer
succeeds. Solver timings can come from cache.

[All 16 focused selections](focused.md) matched the full check sites
and owners. The [receipts](focused-verified.json) and [whole-unit
breakdowns](focused-report-entities.json) preserve 134 flow and 448
proof checks. They overlap the full result.

This was a warm run. [Cache preparation](cache-seed.json) copied
301,309 solver replies and 305 Why3 session and shape pairs from the
validated #418 recovery under the same lock, tool hashes and policy.
No reports or work orders were imported. Compiler verification used
four workers on CPUs 0–1 and 6–7 with CVC5, Z3 and Alt-Ergo at
60 seconds and 4,000 MiB per solver. The [session comparison](session-comparison.json)
covers 1,191 current work orders and 353 sessions,
including 305 regenerated and 48 new sessions.
All 37,377 goal nodes carry the proved flag. This includes intermediate
goals. Neither that count nor the earlier cached results are extra
compiler obligations.

## Complete Lean and source audit

[Focused validation](focused.md#integrated-lean-checks) covered all 62
changed Lean files. [Complete run](lean-complete-verified.json)
`20261216T090421-006d4b9e0992` used Lean 4.34.1 at the implementation
commit with four workers and four threads per process on CPUs 2–5,
24,576 MiB per process. The rehashed incremental build took 271.581 s
and the fresh axiom audit 12.511 s. This used the ordinary imported
artifacts, without a clean build or separate `leanchecker` replay.

All 3,028 project modules, including 54 static task modules, were
audited. The 291,943 declarations used only `propext`,
`Classical.choice` and `Quot.sound` as foundations. Comparison checked
3,144 shared inputs, 3,030 workspace inputs, 18,160 compiled artifacts,
tool hashes, log and successful journal. The generated workspace bytes
match their checked-in counterparts. The regression input inventory
covers all shared and workspace inputs.

## Regression and sample execution

The [reviewed result](regression-final.json) covers all 1,102 final
methods. The [applicability analysis](regression-delta.md) identified
affected dependencies. The [independent final review](regression-review.md)
verified 1,023 retained successes and 79 fresh passes in the original
installation. It also checked the 626 additional fixture and support files.
The only tutorial change is prose. Both extracted Ada lessons are unchanged.
All 103 samples are covered. The observer checks that the persistent
programs stay alive with the expected threads and streams for one
second, then stops and reaps them. This cannot establish a transfer.

The [runtime assumptions](../../../trusted-boundary.md#static-task-boundary)
include the pinned producer, faithful observations, target resources and
Ada lock and service behavior. The physical comparison retains the
worker interpretation and storage parameters described under
[#542](https://github.com/berkeleynerd/silver/issues/542). The delivery claim reaches the request to
publish. External I/O success and an unconditional scheduler progress
claim remain outside it. This record makes no native macOS claim.
Clock support and integrated profile assurance remain with #420 and #421.

## Timing and review scope

[The managed runs](runs.json) cover 85 requests across the lead and
worker checkouts. There were 51 successes, 29 failed commands and
5 interruptions, including deliberate producer rejections, invalid
early fixtures, the failed selector, catalogue corrections and
[Lean iterations](focused.md). No unsuccessful run supplies a pass.
Guest CPU affinities remained disjoint for concurrent managed work and
the peak reservation was eight. The Linux build and test launchers for
the delivery recorded a 65,536 KiB soft stack.

Full native execution took 36,953.018 seconds and the report
audit 9.231 seconds. The managed interval was
2026-12-16 03:35:26 to 2026-12-16 13:51:42 UTC.
Lean, native and regression work overlapped. Their durations do not add
up to delivery wall time.

The lead coordinated the work, integrated the separate proofs, repaired
the auditor and catalogue, and verified the delivery. The live lead
model, effort and attributable usage were unavailable for this interval.
The table gives the subthread model identifiers reported by AgentsView,
the lead's selected efforts, elapsed session seconds, recorded output
tokens and estimated USD at the tool's model prices. Actual backend,
effort and billed cost were unavailable for independent verification.
These later estimates supplement each review's contemporaneous notes.
Elapsed time includes waiting and follow-ups. The policy reviewer also
checked the ALI proof.

| Subthread | Recorded model / selected effort | Seconds | Output tokens | Estimated USD | Result |
| --- | --- | ---: | ---: | ---: | --- |
| `entry_semantics` | gpt-6.3-astra / Max | 2,007 | 52,787 | 13.45 | Proved queue service, arbitrary prefixes and delayed resumption. |
| `entry_reader` | gpt-6.3-astra / Max | 9,727 | 67,287 | 22.45 | Matched original signatures and readers. An unchanged equality needed more memory. |
| `entry_inventory` | gpt-6.2-sol / Extra High | 337 | 11,291 | 0.55 | Identified the evidence fields, ownership and tests. |
| `entry_evidence` | gpt-6.3-astra / Max | 9,638 | 92,255 | 22.94 | Bound the ALI reader to the original source and caller. Repaired the missing comment. |
| `entry_admission_review` | gpt-6.3-astra / Max | 389 | 11,389 | 4.48 | Checked reader and queue semantics. Added finite controls for #578. |
| `entry_policy_review` | gpt-6.3-astra / Max | 1,338 | 24,977 | 10.56 | Found #579–581, verified the repairs and qualified the census premise in #582. |
| `entry_regression_review` | gpt-6.3-astra / Extra High | 484 | 17,045 | 3.18 | Derived the affected tests and conditions on reused successes. |
| `entry_delivery_review` | gpt-6.3-astra / Max | 347 | 11,195 | 4.53 | Reviewed the implementation and final caller proof. No blocker found. |
| `entry_docs_inventory` | gpt-6.2-sol / Extra High | 147 | 6,148 | 0.37 | Found stale descriptions of the finite and persistent examples. |
| `entry_regression_close` | gpt-6.3-astra / Extra High | 332 | 11,838 | 1.87 | Verified every final test, the same installation at both pins and the tutorial fixtures. |
| `entry_closing` | gpt-6.3-astra / Max | 503 | 3,325* | 1.38* | Checked the closing evidence, found #583 and verified the corrected scope. |

\* The closing reviewer recorded 503 seconds of work. The token and
price estimates for that row cover only the portion archived through
13:54:53 UTC. The [review](closing-review.md) ended at 14:01:31 UTC.
