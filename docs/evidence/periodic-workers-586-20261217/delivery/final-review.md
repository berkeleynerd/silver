# Independent closing review of periodic workers

**2026-12-18 UTC · Linux x86-64 · Ready for the owner's merge decision.**
I found no remaining blocker for [#420](https://github.com/berkeleynerd/silver/issues/420)
in [PR #593](https://github.com/berkeleynerd/silver/pull/593). Keep #420 open
through integration on main. The owner retains the merge decision.

| Review boundary | Commit |
| --- | --- |
| Main | `41843ea1b70f489bac6294a0186ce6b3fb9e9937` |
| Validated implementation | `62116a8ac03357dec7e356ad843c451a5a9565a6` |
| Reviewed evidence | `1fac4d09483dd5c2b40a86ef9f360b926140c45d` |

I checked the [delivery record](README.md) against the original managed
journals, retained reports and local artifacts. The evidence commit is a
documentation-only child of the implementation. Its 28 changed paths are
outside the captured native, Lean and regression inputs. I used the
[implementation review](implementation-review.md) through `e29c5d2de1`
and the [repair review](repair-review.md) of its direct child for the
detailed source arguments. This review checks their remaining conditions
against the finished runs.

## Native discharge and #598

I matched the [complete inventory](native-full-inventory.json) for
`20261217T165059-41f14b852193` to the journal, command, input receipt,
completed provenance and all 87 archived and live report files. The
forced whole-project run used three workers, level 2, CVC5, Z3 and
Alt-Ergo, 60 seconds and 4,000 MiB per solver. It began with solver
cache entries and Why3 sessions. Both native execution and audit succeeded.

* The 85 SPARK reports cover 1,496 entities in mode `all` and 80 in
  mode `spec`. The audit identifies 18 imports and 62 vendor specifications.
  I counted 2,474 flow and 21,566 proof checks, all successful, with
  empty skip and assumption-pragma lists. I matched the checks and 6,843
  ancillary diagnostics to all 30,883 SARIF results by rule, site, kind
  and level. Those diagnostics include 433 limitation notes and 6,279
  trusted math notes. The 11 individual timeouts all have successful
  alternatives. Every one of 68,287 proof groups has a valid reply.
* I compared all six [focused selections](focused.md) with the full
  reports by unit, owner, rule, source and check location, preserving
  multiplicities. All 554 flow and 4,549 proof checks recur in the full
  proof. These counts overlap the complete totals.
* The [first full run](first-full-failed.json) and failed focused control
  both missed `Read_Form` at `silver_output_profile.adb:9699:27`. The
  three open Why3 nodes form one chain. Only the Ada body changed among
  2,764 native inputs between full runs. The same command and tool hashes
  apply. The added Static assertion makes the successor equality available
  before either exit. The contract, executable steps and invariants remain
  intact. I reproduced the [site comparison](read-form-reconciliation.json)
  across all 24,037 earlier checks. Six moved and three were added. Z3
  proved the original postcondition in both repaired runs. The full postcondition
  and runtime safety claims retain the same 24 dependency rows each as
  their focused counterparts. All
  seven callers appear in mode `all`.
* I checked [1,199 work orders and 704 session pairs](session-comparison.json)
  against their hashes and the preceding session bytes. The failed
  session was among 311 rewritten pairs. The other 393 pairs were
  unchanged. All 54,184 current goal nodes carry the proved flag.
  Reuse does not establish a cache hit count or explain the old timeout.

## Input applicability and source correspondence

I rehashed the [inputs](input-comparison.json) and matched 3,431 tracked
files to the implementation's Git blobs. Native build and proof inputs
agree exactly. The regression build differs only in two generated checkout
paths and the Alire index timestamp. All twelve native tool digests agree.
All 159 common native and Lean inputs and all 168 common regression and
regression-build inputs agree.

The [focused Lean run](lean-focused-verified.json) covers all 61 changed
modules under `proof/Silver/` and four additional source checks. Its
3,164 shared inputs match the [complete run](lean-complete-verified.json)
`20261217T190734-a7f5c20fc497`. I followed imports from `Silver.Audit`
to all 3,048 project modules and matched the module log, 3,050 workspace
inputs, 18,280 artifact hashes and pinned tools. The Lean 4.34.1 incremental
build and fresh axiom audit passed. The audit covered 295,137 declarations
with only `propext`, `Classical.choice` and `Quot.sound` as foundations.
There was no clean rebuild or separate kernel replay.

I checked the [reader](../../../../src/silver_static_tasks.adb) against
the [language](../../../../language.md#periodic-worker-and-absolute-delay)
and catalogue. The original body selects the time context, one worker,
one procedure, the bounded positive period and fixed guard, update, wait
and protected call. The [physical delivery result](../../../../proof/Silver/PeriodicDelivery.lean)
retains finite inspection precedence and connects the selected source,
job, generated sites, package report and execution. For #594 the
[mixed-reference result](mixed-review.md) keeps each claim's original
list. For #597 the two declaration and five range scans use one observed
proof array. Both are applied at the same package path. The raw SPARK
policy and faithful decoding premises still matter. The theorem reaches
a publication request. Successful external I/O and a unique physical
trace are outside that result, consistent with [#542](https://github.com/berkeleynerd/silver/issues/542).

## Sample, regressions and scope

I matched all 1,116 distinct method names in the fresh, successful
[regression](regression-final.json) to the log of
`20261217T153217-13dd4380b57e`. There were no skips or reused passes.
The [regression review](regression-review.md) covers the full fixture
census and 104-sample manifest. The final log includes the genuine
producer, boundary, pre-producer refusal and mutation tests. The checker
rejects leading-zero Why identifiers (#595) and keeps unexpected worker
records visible in both ALI phases (#596).

I verified all 98 decompressed fixture identities and 26 [product](product.json)
digests, including the original author snapshots. Six reports contain
19 flow and 54 proof checks. The worker has the seven required witnesses
and claim lists of lengths six and twelve. The rebuilt ELF matches the
earlier executable used for the [twelve injected histories](../cases.json).
The unmodified child separately showed twelve Boolean changes in 595
readings before external termination. These observations exercise the
documented behavior. They supply no universal timing or scheduling result.

For #586–590, the [service assumptions](../../../trusted-boundary.md#clock-and-absolute-waits),
[finite arithmetic and scope limits](../../../periodic-workers.md) and
[capacity account](../capacity.md) cover the identified boundaries.
Equality permits the last increment to the reserved horizon. A failed
guard leaves a spinning worker with no further waits or calls. The
qualified Linux wait depends on the selected runtime's 183-day cap
calculation, successful services and nonnegative monotonic samples.
An arbitrary signed abstract schedule need not occur on Linux. Failure
cannot count as a successful release. There is no deadline, fairness,
macOS validation, combined mailbox (#421) or Jorvik assessment (#422)
claim in this disposition.

For #592, the catalogue's `periodic_protected_worker` maps to
`periodic-protected-worker`. The assessment and renderer share a policy
that conditions both clock and delay effects on that construct. I found
the same [eleven reassessments](../../../../rosetta/assessment-periodic-workers-20261217.md)
in the coverage delta and unchanged progression assignments. Events still
needs a waiting peer and manual reset. The retained render checked 7,780
files at `e29c5d2de1`. The entire Rosetta tree and listing are unchanged
through the review target. The [18 board records](all-stages-420.json)
retain the earlier 17 positions and add #592 at Stage 1 with the exact
identifier. I reviewed the recorded render and board comparison.

## Review record

I reconciled 102 managed journals, including 33 failures and 69 successes.
The recorded intervals show a peak of eight workers with disjoint
concurrent CPU masks. I used lightweight read-only checks on guest CPUs
2–4 and launched no builds, tests or proofs. The harness goal was unset.
The selected reviewer was GPT-6.3 Astra (`gpt-6.3-astra`) at Max effort.
Only the GPT-6 family was visible to this reviewer at runtime. Exact
backend settings, attributable token usage and billing were unavailable
to me. Inspection spanned at least 384 seconds from 02:08:23 to
02:14:47 UTC on 2026-12-18.
