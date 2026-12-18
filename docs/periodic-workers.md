# Periodic worker with absolute waits

[Language](../language.md#periodic-worker-and-absolute-delay) ·
[Sample](../samples/periodic_worker/protected_example.adb) ·
[Linux evidence](evidence/periodic-workers-586-20261217/README.md) ·
[Capacity](evidence/periodic-workers-586-20261217/capacity.md) ·
[Issue #420](https://github.com/berkeleynerd/silver/issues/420)

The sample toggles a private Boolean after each 100 ms target. The worker
samples `Clock` during activation. If that sample is at 40 ms, the first
three targets are at 140, 240 and 340 ms. A worker first scheduled again
at 315 ms can handle the first two without waiting for time to advance.
It still requests 340 ms next. Resetting the deadline to the wake time
would change that sequence. There is no application output.

Use `silver check samples/periodic_worker/main.adb` to check membership
and `silver compile samples/periodic_worker/main.adb` to verify and build.
Observe the resulting executable for a bounded time and stop it externally.
Main returns after activation. The partition remains active under the
[static task assumptions](trusted-boundary.md#static-task-boundary).

## Admission and composition

The [reader](../src/silver_static_tasks.adb) selects the timing syntax by
the single `with Ada.Real_Time;` on the body. The declaration is an
ordinary library-level single task. Exactly one task calls the single
protected procedure. If a second task is present it calls the protected
entry. Each task has exactly one call site. The procedure has the
existing private scalar state, local, assignment and branch rules. It
has no path to a delay, entry or second lock. There is no clock access
in Main, the protected object, the finite package or the untimed loops.

The closed syntax fixes the overloads, shadowing rules and guard needed
to justify the wait. The two task-local objects are the constant
`Period` and variable `Next`. Positive decimal milliseconds fit the
full positive GNAT `Integer` range. The fixed seconds literal reserves
the implementation's lookahead. All three original units, including
comments, fit the existing 4,096 bytes and 63 operators. These scope
choices bound the state and proof work. Ada permits other programs.

The [source correspondence](assurance.md#periodic-worker) checks the
body context, declarations, completion and end names and the positions
of all five time expressions. The finite inspection retains precedence.
The protected action is checked on its full declared state domain at
each acquisition. A wait never holds the protected object. When a
delay completes, dispatch and acquisition may still take arbitrarily
long. The worker can have one deadline or one call outstanding.
History indices in the proof require no application counter or buffer.

## Where releases end

GNAT 16.1 on Linux x86-64 represents both types in integer nanoseconds.
Write `L = −2^63`, `U = 2^63 − 1`, `D = 15811200 × 10^9` and
`H = U − D = 9207560836854775807`. For a period of `m` milliseconds,
`p = m × 10^6` is positive and at most 2,147,483,647,000,000 ns,
strictly below D. The [arithmetic proof](../proof/Silver/PeriodicTime.lean)
accounts for the constructor intermediates and the full signed domains.

For every positive representable span p, `H − p ≥ −D ≥ L`. The
comparison is safe even at either end of the time range. On success,
`L ≤ Next < Next + p ≤ H`. Equality at `H − p` reaches H.
At `H − p + 1` or above, the addition is never evaluated. The state
then stays fixed forever. There are no more waits or calls. The loop
can consume a CPU and starve other work. There is no fairness guarantee.
The corresponding arithmetic at `U − p` is safe as well, but the
runtime needs the extra margin explained below.

For initial sample s, target k is `s + k × p` for positive k.
At most `max(0, floor((H − s) / p))` targets can be issued.
This difference and count are mathematical integers. The executable
never subtracts an arbitrary signed starting time from the horizon.
[Prefix safety](../proof/Silver/PeriodicSafety.lean) and the
[history argument](../proof/Silver/PeriodicHistory.lean) cover all finite
prefixes, including indefinite stalls. They do not imply that any
particular target is reached.

## Waiting consumer

The [periodic mailbox](../samples/periodic_mailbox/protected_example.adb)
uses the same deadline sequence as the standalone worker. Only the
producer uses `Ada.Real_Time`. The consumer calls `Gate.Take` in a loop.
Either task can be declared first. The bodies follow declaration order.
The 1,388 source bytes include the specification, body and null Main.

Suppose the consumer queues at the initially closed barrier. The producer
waits outside the lock, then calls `Signal`. Once admitted, it stores 42
and opens the barrier. Service can now run `Take` before the producer
releases the lock. The entry sees 42, writes 41 and clears `Pending`.
This visit belongs to the consumer even though the producer still holds
the lock. Another schedule can leave the value pending across multiple
releases. Those signals coalesce.

If the guard fails, the producer issues no further calls. A consumer
that has already queued at a closed barrier can stay there forever.
The [execution proof](../proof/Silver/PeriodicMailbox.lean) also covers
programs whose entry leaves the barrier open, allowing further visits.
A bounded observation of the silent program cannot establish a delivery.

The [Linux probes](evidence/integrated-mailbox-602-20261218/README.md)
exercise both orders. The [Rosetta assessment](../rosetta/assessment-periodic-mailbox-20261218.md)
explains why clearing the flag in `Take` does not supply an independently
callable manual reset.

## Clock and wait contract

An internal delay sample c can be much later than the author guard.
The pinned runtime requests the signed minimum of the target and an
unchecked machine addition of D to c. Let n be the preceding deadline
or the initial sample. Monotonicity and the previous expiration imply
`n ≤ c`. If the target is still in the future, `c < n + p ≤ H`,
so the addition fits, and `n + p ≤ c + D`. The runtime uses the exact
requested target. If `c > H`, every possible request is already due.
The linked binary wraps its internal sum in that case, and the signed
minimum still takes the already-due path. The unchecked wrap is a fact
about this specific runtime binary. Author arithmetic is checked.

A guard using only `Time_Last − Period` could request a future time at
`c = H + 1`. The internal sum would wrap to L and the wait could
return too early. The 183-day reserve prevents that failure. GNAT
retries a zero or interrupted timed wait with the same absolute target.
The service must honor expiration on the same monotonic clock. A due
request can return immediately. Neither path guarantees a dispatch time.

See the [trusted boundary](trusted-boundary.md#clock-and-absolute-waits)
for initialization, clock conversion, lock and service premises. Service
failures can prevent activation, corrupt a reading, cause an early
return, block forever or terminate execution. There is no guaranteed
application error notification. Such a failure cannot count as a
successful wait or release. No proof of timing quality or fault recovery
is claimed.

## Verification

The pinned producer and build receive the same original source snapshots,
runtime files and compiler-owned [configuration](protected-objects-report-capacity.md#producer-and-audit).
No author annotation or replacement program is required. In addition to
ordinary initialization and protected action obligations, the package owns
the following evidence.

| Evidence | Requirement |
| --- | --- |
| Each worker declaration | One ceiling witness and one proof that its task body cannot end |
| Five time sites | Proved range checks at both constructor selectors, both distinct minus signs and the plus sign, with matching original and check locations |
| External declarations | The five selected `a-reatim.ads` identities, separate from covered application entities |
| Effects and runtime safety | The producer depends on the protected procedure and all five clock operations. The consumer depends only on the entry. Each effects list has one reference per target and each runtime-safety list has both predicates per target. |
| Both ALI phases | Each task has its own instance, direct calls, locking edge and effects. Six direct callees belong to the producer. With a peer, the entry, queue, sole consumer call and synchronization set must also match. |

The comparison is intrinsic. The implicit delay reads synchronized
`Clock_Time`, as does `Clock`. Only the protected object is a shared
output. The delay contributes no direct author subprogram call and no
separate range row for the already typed `Next`. The null Main has no
ceiling witness. A worker's nontermination is compatible with completion
of each protected action and of verification itself.

The [obligation model](../proof/Silver/PeriodicObligations.lean)
accounts for the new clock, flow, range and finite control obligations.
The [pipeline](../proof/Silver/PeriodicPipeline.lean) uses the external
contract for faithful generation, bounded proving on the verified
workload, fixed libraries, build completion and initial state and step
correspondence. The signed abstract schedules quantify possible
machine choices. Physical observations use normalized nonnegative Linux
clock values. An arbitrary signed schedule need not be physically
realizable.

The [application policy](../src/silver_library_reports.adb) checks raw
reports and the [ALI reader](../src/silver_static_task_evidence.adb)
checks both byte streams. The Lean [projection](../proof/Silver/StaticTaskProjection.lean)
operates on the same decoded claims, sites and predicate references,
after name resolution. Faithful decoding preserves the original reference
lists and their claim keys. The [mixed-list proof](../proof/Silver/PeriodicReferences.lean)
allows action and clock targets in any order. Splitting a list preserves
multiplicities, so an omitted action or a duplicate time operation still
fails the check. [Delivery](../proof/Silver/PeriodicDelivery.lean)
uses these results for the particular package report issued for the job.
The [independent checker](../scripts/check_evidence.py) also examines
the producer's Why work orders and SARIF. Test observations supplement
the source and discharge arguments.

The [worker witness scan](../proof/Silver/PeriodicWitness.lean) reads
one decoded proof list. It checks each declaration rule exactly once
per worker, then all five arithmetic slots for the producer. The [driver](../proof/Silver/StaticTaskProjection.lean)
derives both columns from that list. A second witness for one slot
cannot supply a missing witness for another, even if the total is
seven for one worker or nine for the pair.
The same scan with timing disabled retains the ordinary worker checks
and excludes worker range rows from Main and untimed packages.

## Review and validation

The [periodic mailbox delivery](evidence/integrated-mailbox-602-20261218/delivery/README.md)
records the Linux checks for [#421](https://github.com/berkeleynerd/silver/issues/421).
The [closing review](evidence/integrated-mailbox-602-20261218/delivery/closing-review.md)
verified that these results apply to `d34b71aa4a`.
The [two repairs](evidence/integrated-mailbox-602-20261218/delivery/README.md#findings-and-repairs)
prevent cross-operation Why identifier collisions and connect the consumer's
original claim lists to the verified job. The [linked program review](evidence/integrated-mailbox-602-20261218/delivery/independent-runtime-review.md)
covers both task orders and the limits of the silent observation.

### Mailbox merge and additional review

[PR #610](https://github.com/berkeleynerd/silver/pull/610)
[merged on December 18](https://github.com/berkeleynerd/silver/commit/934f312f0cf7e172a73083df5eed24676c6deb0c)
with the exact tree of reviewed head `5fc6b414fb`. At the owner's request,
Gemini 4 Carbon (High) reviewed the runtime paths, proofs and retained
products for both declaration orders. It found no blocker. Antigravity
confirmed the model selection. High effort was requested. The static
review took 638 seconds and reported 1,231,706 total tokens. Cost and
a separate backend revision were unavailable.

The lead checked the linked instructions, source positions and claim
lists against both retained products. Two optional suggestions remain
outside this delivery.

* The [independent audit](../scripts/check_evidence.py) checks Why IDs
  across work orders. The [native driver](../src/silver.adb) checks SPARK
  reports and both ALI phases under the [tool contract](trusted-boundary.md#static-task-tool-contract).
  Adding a native Why reader would duplicate the ID check.
* The [advisory policies](static-tasks.md#additional-reviews-of-the-published-head)
  differ on location checks for operator reassociation. Neither package
  report contained this warning. Advisories cannot discharge proofs.

For each order the independent audit accepted the original evidence and
rejected four altered copies. The changes reused the entry's Why ID,
assigned a clock reference to the consumer, placed a warning in the
worker, or replaced a required timing proof with an action warning.

### Standalone periodic worker

[PR #593](https://github.com/berkeleynerd/silver/pull/593)
[merged on December 18](https://github.com/berkeleynerd/silver/commit/41405453227850b67a6207584f3a1b290299d918)
with the exact tree of reviewed head `7f1a5346a6`. The
[independent closing review](evidence/periodic-workers-586-20261217/delivery/final-review.md)
covered `1fac4d0948`. The final commit added the review and its index link.

The [Linux delivery record](evidence/periodic-workers-586-20261217/delivery/README.md)
binds the complete compiler proof, source audit and regression results
to [`62116a8ac0`](https://github.com/berkeleynerd/silver/tree/62116a8ac03357dec7e356ad843c451a5a9565a6).
The [timing review](evidence/periodic-workers-586-20261217/timing-review.md)
requested explicit assumptions, service failures and a distinction
between abstract signed times and Linux observations. The
[service contract](trusted-boundary.md#clock-and-absolute-waits)
and [compiled sample evidence](evidence/periodic-workers-586-20261217/README.md)
now cover those points. The latter distinguishes the unmodified process
from the controlled histories.

| Finding | Disposition |
| --- | --- |
| [#594](https://github.com/berkeleynerd/silver/issues/594) | The [reference proof](../proof/Silver/PeriodicReferences.lean) at `ee0d15e065` and driver change at `5fe1d2ea7a` establish the split from the two original combined lists. [Independent review](evidence/periodic-workers-586-20261217/delivery/mixed-review.md) confirmed the repair. |
| [#595](https://github.com/berkeleynerd/silver/issues/595) | `0a97538c14` rejects noncanonical numeric Why identifiers. The [mutation test](../tests/test_periodic_audit.py) covers a leading zero that would alias another check. |
| [#596](https://github.com/berkeleynerd/silver/issues/596) | `493712dde1` removes only the designated worker's direct-call row from the general package census. Unexpected worker queue, object and Main global rows remain visible to the auditor. [Both ALI phases](../tests/test_static_task_evidence.py) are exercised. |
| [#597](https://github.com/berkeleynerd/silver/issues/597) | `bdf6c785b0` proves the two declaration and five arithmetic scans over one list. `e29c5d2de1` derives the projections at delivery. The [implementation reviewer](evidence/periodic-workers-586-20261217/delivery/implementation-review.md) confirmed the repair and the scope limits below. |
| [#598](https://github.com/berkeleynerd/silver/issues/598) | `62116a8ac0` makes the remaining scan equality explicit after each token. The [independent review](evidence/periodic-workers-586-20261217/delivery/repair-review.md) checked the unchanged result contract, regenerated source representation and focused proof. The [check comparison](evidence/periodic-workers-586-20261217/delivery/read-form-reconciliation.json) accounts for the original timeout and every affected check. |

The [report review](evidence/periodic-workers-586-20261217/policy-review.md)
and [regression review](evidence/periodic-workers-586-20261217/delivery/regression-review.md)
distinguish the genuine producer output from the altered inputs that
exposed the two independent checker defects.

### Additional review of the published head

On 2026-12-18 the owner requested a Gemini Carbon High review of
[`7f1a5346a6`](https://github.com/berkeleynerd/silver/commit/7f1a5346a6d3701aa65cc456ff63892b88456f73).
Antigravity confirmed selection of Gemini 4 Carbon (High) with high effort.
The static review took 902 seconds and reported 932,977 total tokens.
Cost and a separate backend revision were unavailable.

The reviewer found no blocker in the linked wait path or proof coverage.
The lead checked the [twelve retained histories](evidence/periodic-workers-586-20261217/cases.json)
and the worker checks, dependency lists and call edges for seven fixtures
and the compiled sample. These checks reused the Linux evidence.
Three suggestions required no change to this delivery.

* The [independent audit](../scripts/check_evidence.py) already rejects
  numeric owner aliases. Checking them locally in the native entity map
  would duplicate that safeguard for the periodic reports.
* The [Oracle](../oracle.md) permits patch differences. Retain the
  [release checks](../tests/test_static_task_evidence.py) across both units
  and the audit's comparison with SARIF. The clock qualification still
  depends on the reviewed runtime.
* The [ALI reader](../src/silver_static_task_evidence.adb) checks the worker's
  global effects and requires empty direct calls for the other owners.
  The #420 syntax excluded entries. Additional checks on non-worker
  global records would guard against inconsistent producer output.
  All 24 observed non-worker records reported zero entry calls,
  suspensions and unsynchronized accesses.

## Scope beyond this example

The [Rosetta assessment](../rosetta/assessment-periodic-workers-20261217.md)
revisits eleven tasks. No task advances a stage. These limits explain
what is still missing.

* **Time operations and placement.** A fixed positive literal gives one
  exact span throughout the recurrence. Variable periods, other time
  constructors, conversions, comparisons and arithmetic need their own
  bounds and proof obligations. A fresh clock sample on every iteration
  would change the catch-up rule. One-shot waits have no repeated release
  to establish. All stay outside this worker form. Keeping the clock and
  wait in the worker preserves the finite, clock-independent contracts of
  Main and package routines. A delay inside a protected action could
  block while holding the lock.
* **Composition.** The [periodic mailbox](#waiting-consumer) permits
  a single waiting caller. Additional timed workers or locks would
  require a wider interference analysis. **Events** still needs an
  [independent manual reset](../rosetta/assessment-periodic-mailbox-20261218.md).
  The workers share no output stream. Author-selected priorities would
  require a separate ceiling analysis under the
  [integrated profile](ravenscar-tasking-plan.md#concrete-drivers-and-boundaries).
* **Other waits and scheduling.** Relative delay changes the reference
  time and lies outside Ravenscar. [#422](https://github.com/berkeleynerd/silver/issues/422)
  will assess relative waits, richer barriers and additional queued
  callers after integrated Ravenscar delivery. That assessment grants no
  language support. Fair dispatch, bounded lateness and meeting deadlines
  would require progress and schedulability assumptions beyond the
  [clock contract](trusted-boundary.md#clock-and-absolute-waits).
