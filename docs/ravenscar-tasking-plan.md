# Bounded Ravenscar tasking — priority plan, 2026-11-22

## Selection and scope

**Selection on 2026-12-18.** The [owner authorized](session-memory.md#2026-12-18--integrate-the-periodic-mailbox-and-authorize-follow-up-research)
the [integrated mailbox](#integrated-mailbox-delivery) through a validated,
independently reviewed PR. The subsequent Jorvik work is an assessment.

**Selection on 2026-12-16.** After the static task merge, the owner selected
[protected entries](#protected-entry-delivery) through independent review.
The [roadmap](../roadmap.md#near-term-feature-queue) lists the five increments.

**Selection on 2026-12-15.** The owner selected [static tasks](#static-task-delivery)
after the protected-object merge. The [delivery sequence](../roadmap.md#near-term-feature-queue)
keeps entries, time and integrated profile support separate.

**Sequencing on 2026-12-11.** Procedure effects merged in
[PR #482](https://github.com/berkeleynerd/silver/pull/482). The owner requested
sub-issues covering the entire protected-object increment and subsequently
authorized delivery of all four through a reviewed PR. The
[roadmap](../roadmap.md#near-term-feature-queue) records their order.

**Selection on 2026-12-04.** Bounded packages and the #444 scalar-expression
batch are delivered. The owner has now selected
[#445 procedure effects](procedure-runtime-effects.md) before protected objects
#417, then a reassessment of the next unit. That batch is sequential: it does not
admit output from tasks or protected operations, nor change #421's output-ownership
boundary. The remaining Ravenscar order and immediate Jorvik reassessment stay
planned, without new implementation authorization.

**Implementation selected, 2026-11-22.** Following PR #412's merge, the owner
authorized #416 and the upfront #421 feasibility check, with relevant Rosetta
samples delivered alongside each new feature. The
[dated authorization](session-memory.md#2026-11-22--bounded-packages-and-ravenscar-feasibility-authorized)
superseded the earlier planning-only status for this first increment. At that
point the other implementation issues remained in Backlog. The runtime
check does not complete #421's later integrated-assurance scope.

The earlier planning selection established the five language foundations below
and Ravenscar profile support, followed immediately by a reassessment of Jorvik.
This replaces waiting for the entire natural language surface or generic Rosetta
progression before considering concurrency. That planning selection alone did
not authorize implementation or an Oracle amendment.

The named-array review response and validation are complete in merged PR #412.
[Milestone 28](https://github.com/berkeleynerd/silver/milestone/28) remains active.
Library packages, protected objects, static tasks, protected entries and
periodic workers (#416–#420) have merged. Integrated assurance (#421)
remains open.
The milestone describes one small useful Ravenscar-compatible fragment, not all
Ada tasking, every profile-permitted construct or a new task scheduler/runtime.

## Ordered increments and completion boundaries

| Order | Issue | Included outcome and assurance boundary |
| --- | --- | --- |
| 1 | [#416 — Library packages and application units](https://github.com/berkeleynerd/silver/issues/416) | A bounded static package specification/body and Main, ordered visibility, initialized library state and nonrecursive package subprograms. Establish the complete dependency/elaboration model, exact author-unit closure and unit/entity audit coverage. |
| 2 | [#417 — Protected state and operations](https://github.com/berkeleynerd/silver/issues/417) | One library-level protected object with initialized private Integer/Boolean state and nonblocking procedures and functions. The environment task is the sole caller. Derive ownership, shared access, preserved state and allowed call effects, with priority-ceiling rules. |
| 3 | [#418 — Static tasks and persistent loops](https://github.com/berkeleynerd/silver/issues/418) | A finite static set of library-level task objects/bodies, activated after elaboration, with restricted loops whose end is unreachable. Establish concurrent step/finite-prefix safety while retaining existing finite-program guarantees. |
| 4 | [#419 — Protected entries and barriers](https://github.com/berkeleynerd/silver/issues/419) | One procedure and one entry on the singleton. A private Boolean guards the entry. One worker per operation, null Main and direct calls bound the queue to one. |
| 5 | [#420 — Clock and absolute delay](https://github.com/berkeleynerd/silver/issues/420) | Selected real-time clock, Time/Time_Span arithmetic and `delay until` for periodic workers. Cover full-domain time arithmetic and horizon exhaustion with executable behavior and explicit environmental assumptions. |
| Integration across 1–5 | [#421 — Ravenscar profile and complete assurance](https://github.com/berkeleynerd/silver/issues/421) | Establish the pinned profile/runtime recipe at the start, before protected/task code needs it; close the combined delivery with complete current-input native/Lean/source assurance, regression coverage and independent review. |
| Immediately afterward | [#422 — Reassess Jorvik](https://github.com/berkeleynerd/silver/issues/422) | Use delivered Ravenscar experience and real examples to decide whether richer barriers, additional entries/waiters or relative delay justify the next increment. This selects an assessment, not automatic Jorvik implementation. |

The real-time branch serves periodic behavior; basic event-driven synchronization
does not depend on clock support. The ordering remains the owner's near-term
priority. Focused development may overlap separable work within the host's shared
allocation, but dependencies and complete assurance remain explicit. These issues
are reviewable increments, not five separate mandatory cold proof cycles or a
license to label incomplete tasking supported. Reuse matching evidence under the
existing [development workflow](../development.md#proof-loop-and-validation),
with a shared final checkpoint for the selected combined capability.

## Protected object delivery

The reviewed Linux x86-64 implementation supports one library-level protected
object of an anonymous type with initialized private Integer and Boolean state,
nonblocking procedures and read-only functions.
The environment task calls operations directly from Main or through ordinary
package procedures. The counter exercises the range boundary, the mailbox
exercises a coherent update of a value and a Boolean occupancy flag, and
Singleton exercises the same instance through direct and wrapped calls.
[#417](https://github.com/berkeleynerd/silver/issues/417) · [Language rules](../language.md#library-level-protected-scalar-object) ·
[Delivery assurance and validation](protected-objects.md#delivery-assurance-and-validation)

- [#508](https://github.com/berkeleynerd/silver/issues/508) owns visibility,
  permitted callers and nested calls, static ceilings, lock acquisition and
  aggregate resource bounds. The [Linux feasibility record](evidence/ravenscar-feasibility-421-20261122/README.md)
  reports ordinary mutex exclusion and `SCHED_OTHER` with ceiling locking
  ignored on the unprivileged host. Select rules sound under the available
  behavior or establish the specific runtime premise required by a broader rule.
- [#509](https://github.com/berkeleynerd/silver/issues/509) owns original-unit
  selection, private-name resolution, elaboration and initialization before
  any call. Bind those rules to the actual readers and preserve the same
  source and compiler-owned profile configuration through proof, build and binding.
- [#510](https://github.com/berkeleynerd/silver/issues/510) owns whole-call-chain
  access and blocking checks, prevention of cyclic locking, and state preservation
  through every execution of the sole environment task. Separate reads can observe
  intervening updates in that task. Prove operation semantics and automatic
  discharge on the full admitted domains, including callers through wrappers.
- [#511](https://github.com/berkeleynerd/silver/issues/511) owns the shared
  Linux checkpoint and parent reconciliation. Verify the counter and mailbox
  through the compiler, exercise rejected direct access, mutation by a function
  and indirect blocking, and audit each owned object and operation. Cover missing
  and unproved records even when the producer exits zero. Complete applicable
  GNATprove, Lean actual-source and axiom checks, regressions and independent
  proof review on the delivery inputs. Update the specification, catalogue,
  assurance and support records, and assess Rosetta as described below.

PR #513 includes the workspace filename repair for long package unit names and
the Singleton sample and Rosetta progression.
[#514](https://github.com/berkeleynerd/silver/issues/514) ·
[#515](https://github.com/berkeleynerd/silver/issues/515) ·
[PR #513](https://github.com/berkeleynerd/silver/pull/513)

All four sub-issues are complete. The [verified merge on `main`](https://github.com/berkeleynerd/silver/commit/85de4bb2f68364bb3b517197eda95da02041637d)
delivered #417 on 2026-12-15. Tasks and
activation belong to #418, waiting entries and queue bounds to #419, time and
delay to #420, and integrated runtime and output ownership to #421. The mailbox
operations for #417 can be exercised by ordinary sequential callers.

## Static task delivery

[#418](https://github.com/berkeleynerd/silver/issues/418) starts from
the [Linux feasibility evidence](evidence/ravenscar-feasibility-421-20261122/README.md)
and the [protected operation proof](protected-objects.md#delivery-assurance-and-validation).
The [bounded task design](static-tasks.md) fixes the declaration order,
name rules, calls, diagnostics, ownership and Main form in [PR #553](https://github.com/berkeleynerd/silver/pull/553).
The [Linux producer record](evidence/static-tasks-547-20261215/README.md)
covers distinct and shared targets and the
[resource calculation](evidence/static-tasks-547-20261215/capacity.md)
bounds the chosen forms. See the [assurance argument](assurance.md#static-tasks-and-persistent-loops)
and [runtime boundary](trusted-boundary.md#static-task-boundary) for the
scope of the resulting claims.

The [prefix proof](../proof/Silver/StaticTaskPrefix.lean) starts activation
after sequential elaboration. It permits a worker to run while another
is still activating, to wait at a busy object and to continue after Main
returns. Safety applies to every finite prefix without assuming a fair
schedule. The [exclusion of getters and wrappers](#getter-observations-across-task-switches)
follows from the admitted program. Task-free units retain their finite
results. The [report policy](../proof/Silver/StaticTaskPolicy.lean) checks
the owner and location of each worker's ceiling and nontermination pair,
including when the two workers call the same action.

The [Linux execution checks](evidence/static-tasks-547-20261215/delivery/README.md#regression-and-sample-execution)
exercise admitted and rejected topologies and incomplete evidence.
The observer checks each persistent executable for one second, sends
SIGTERM to its process group and reaps it. The [delivery record](static-tasks.md#delivery-checks)
maps the [five work items](../roadmap.md#near-term-feature-queue) to the
parent. The [merge on main](https://github.com/berkeleynerd/silver/commit/82b0d5d1a06e9c15aec09b521b3a89eaf641bca3)
completed all five and closed #418 on 2026-12-16.

## Protected entry delivery

[#419](https://github.com/berkeleynerd/silver/issues/419) adds one
parameterless procedure followed by one parameterless entry on the
protected singleton. The barrier names a private Boolean component
directly. Two persistent workers each call one operation, covering
both in either worker order. Main is null. No wrapper, nested call
or second acquisition can introduce another caller. The
[entry rules](../language.md#protected-entry-barriers) preserve the finite
and procedure-only forms.

The sole caller can have at most one call pending. Calling a closed entry
suspends that caller outside the lock. If the procedure opens the barrier
with a call queued, service uses the updated state before release. Each
action must be safe over its full declared domains. The [prefix proof](assurance.md#static-tasks-and-persistent-loops)
covers a barrier that stays closed forever. It assumes no fairness.
The [original Linux delivery](evidence/protected-entries-570-20261216/delivery/README.md)
covers the original units, both ALI phases, automatic discharge, rejection
controls, tests and review. The [#584 follow-up](evidence/protected-entries-570-20261216/repair584/README.md)
qualifies completion after an early wake on the selected general entry path.
The [merge of PR #576](https://github.com/berkeleynerd/silver/commit/ba72ed470ea52eba6debdb3098852148e3127f49)
completed #419 and its five increments on 2026-12-16.

## Periodic worker delivery

[Issue #420](https://github.com/berkeleynerd/silver/issues/420) adds the
[periodic worker](periodic-workers.md) to the static task family. The
[original sample](../samples/periodic_worker/protected_example.adb)
uses `Ada.Real_Time.Clock` during activation and an absolute wait before
each protected call. Its guard reserves the pinned Linux runtime's
183-day lookahead. At exhaustion it repeatedly fails the guard.
The [language rules](../language.md#periodic-worker-and-absolute-delay),
[service qualifications](trusted-boundary.md#clock-and-absolute-waits)
and [evidence](evidence/periodic-workers-586-20261217/README.md) cover
late wakeups, finite arithmetic and failure outcomes. The [five
increments](../roadmap.md#near-term-feature-queue) keep clock support
separate from combined Ravenscar assurance in #421. Relative delay
remains outside this language.
The [merge of PR #593](https://github.com/berkeleynerd/silver/commit/41405453227850b67a6207584f3a1b290299d918)
completed #420 on 2026-12-18.

## Integrated mailbox delivery

The [remaining #421 work](../roadmap.md#near-term-feature-queue) combines
the [periodic producer](../samples/periodic_worker/) and the
[waiting consumer](../samples/static_task_mailbox/) in one silent application.
Keep the original three units, shared 4,096 bytes and 63 operators, null
Main, one protected object, a procedure followed by a Boolean-guarded
entry, and one caller per operation. Accept either worker order. Only
the procedure caller has the fixed periodic body. Preserve both existing
forms, all name exclusions, and the full declared scalar domains.

Check the pinned Linux configuration through proof, compilation and binding.
Account for default priority and ceiling, activation, both task stacks,
the one-place queue, clock state, application storage and report bounds.
Keep output and nested calls outside this fragment. The producer waits
outside the protected action. A queued consumer may be served on the
producer's updated state before unlock. Attribute that service to the
waiting caller. At clock exhaustion the producer issues no more calls.
Cover possible consumer steps as well as a call left queued forever.
Assume no scheduling fairness, deadline guarantee or eventual delivery.

Check focused native contracts, source and execution proofs, and actual
proof and build reports for both declaration orders. Exercise altered
guards, wrong roles, displaced timing checks and missing task evidence.
Reuse prior evidence only for matching inputs. After focused checks,
run the [integrated validation](#feasibility-and-validation-plan) once
on the combined inputs and resolve independent review findings. Reassess
Rosetta **Events** against its manual reset and observable behavior.
A silent bounded observation cannot demonstrate a delivery. Record the
cost, limits and remaining needs for [#422](https://github.com/berkeleynerd/silver/issues/422).

## Concrete drivers and boundaries

The [protected counter](../samples/protected_counter/) exercises a finite
sequence of calls. The [mailbox](protected-entries.md) has a producer and
a consumer. The harness observes the silent process for a bounded time
and stops it externally. That observation cannot tell us whether the
consumer has received a value.

The [periodic sample](../samples/periodic_worker/) has no waiting peer.
The [Rosetta reassessment](../rosetta/assessment-periodic-workers-20261217.md)
records why **Events** still needs the timed signal, waiting caller and
manual reset together. No general tasking or clock interface is admitted.

At each increment, assess and deliver the relevant Rosetta samples its new forms
unlock, as requested by the owner. For packages, assess module/interface and
package-state tasks before choosing the driver; preserve each task's actual
requirements. Name the concrete candidates and exclusions in the capability
record rather than promising that the broad package identifier is supported.

The first fragment needs no general records, enumerations, generics, heap,
dynamic task creation, task arrays, arbitrary `while` loops, task rendezvous,
interrupt handling or multicore scheduling. The environment task in #417 uses the
default priority, and the protected object uses the default ceiling. Author
priority aspects are excluded. Any explicit priority policy for concurrent
tasks belongs to the integrated assessment in #421. One target CPU is a reasonable
initial restriction; it is separate from the development host's eight-CPU proof
worker budget. All omissions need their scope purpose stated in the eventual
language rules, rather than being attributed to Ada when they are Silver choices.

## Oracle compatibility and proof work

The [Oracle](../oracle.md) remains unchanged. Application authors supply no
contracts, invariants, flow annotations or other extra assurance facts. Admission
must stay decidable before invoking a prover. Derive state ownership, call/effect
sets, callers of entries, initialization and required arithmetic/ceiling facts
from the admitted source and selected library contracts, and cover all permitted
inputs, interleavings and compositions. A successful example or the absence of
observed races is not the universal argument.

The pinned [SPARK concurrency guide](../references/spark/16.1/docs/ug/en/source/concurrency.rst)
expressly allows `Profile (Ravenscar)` and
`Partition_Elaboration_Policy (Sequential)` in a configuration pragma file.
The [SPARK tasking rules](../references/spark/16.1/docs/lrm/source/tasks-and-synchronization.rst)
also permit Jorvik. Silver's [current configuration](protected-objects-report-capacity.md#producer-and-audit)
uses it with seven restrictions to preserve the Ravenscar requirements and
select GNAT's completion loop. Use that configuration consistently for
proof, compilation and binding and retain all original application units. This preserves the sole permitted
source pragma, `SPARK_Mode (On)`, without hidden annotated replacements. Selecting
configuration outside author source is a concrete implementation route, not
permission to add assumptions or suppress required checks.

SPARK's [tasking rules](../references/spark/16.1/docs/lrm/source/tasks-and-synchronization.rst)
require an unreachable task-body end for both profiles. The #418
[persistent execution model](../proof/Silver/StaticTaskHistory.lean) includes
reachable waiting states and keeps finite-program completion separate.
Verification must finish automatically even when a service task runs indefinitely. Safety, bounded queue
storage, locking requirements, scheduler fairness and deadline satisfaction are
different properties. State precisely which are established and which runtime or
environmental assumptions apply; Bronze/Silver discharge alone is not a hard
real-time schedulability result.

Protected operations must preserve their state for every permitted caller.
Do not carry a fact observed before a protected call across an intervening task
as if the execution were sequential. Infer complete potential call chains for
data-sharing, blocking, cyclic-locking and priority-ceiling checks. Keep task
output under explicit ownership or outside the initial fragment: existing output
contracts assume no simultaneous writer and do not automatically become safe for
all tasks merely because a protected mailbox exists.

For time, specify the admitted predefined operations and their actual contracts
and effects. Repeated `Next := Next + Period` requires an explicit full-domain
argument at the finite Time limit. Do not silently presume an unbounded clock,
weaken input domains or add author proof annotations to discharge this case.

### Getter observations across task switches

The [#418 package](static-tasks.md) excludes getters and ordinary
procedure wrappers. The finite package still excludes workers. The
[rejection controls](../tests/test_static_task_inventory.py) exercise this
boundary. If a future fragment admits both, extend the
[ordinary procedure output prefix](protected-objects.md#response-to-review-543)
argument to all permitted schedules. Each getter must read the protected
state at its own acquisition. A task resuming the wrapper or copying back
its outputs must preserve intervening changes to shared state. Keep
ordinary output visibility and alias checks.

Use a deterministic schedule in the regression. Start a cell at zero.
One wrapper initializes two `out` formals with separate calls to the same
getter. Between calls a second task sets the cell to one. For that schedule
the outputs must be `(0, 1)` and the final cell must be one. Without the
writer the outputs must be `(0, 0)` and the cell must remain zero. If the
first tasking fragment excludes this interference, check that exclusion
instead. These examples complement the safety proof over all schedules.

## Feasibility and validation plan

The initial #421 feasibility check covered the pinned runtime and
configuration on Linux. The [periodic worker evidence](periodic-workers.md#verification)
identifies the clock obligations and report entities for one worker.
Integrated assurance must also account for the entry caller and the
effects of both workers in the same application. Existing GNAT and OS
runtime components retain their documented trusted status. Any new
Silver-owned wrappers must be SPARK with complete native verification.

Define bounded program-unit count, dependency depth, total source, initialized
state, task stacks, queues and report capacity for the chosen forms. Preserve a
small explicit total-program bound initially where adequate; multiple units do
not grant an unchecked multiplication of the current 4,096-byte allowance.
This does not reopen the deferred broad unbounded-programs work by default.

Before an expensive integrated checkpoint, require focused success for every new
or changed helper's complete contract, native caller/callee coverage and relevant
Lean targets. At the stable combined checkpoint, complete native verification,
Lean source/semantic/discharge and module/axiom audits, the affected regression
and sample coverage, and independent critical proof review. Use the ordinary
cache/applicability rules, with no new mandatory cold build, second proof kernel
or scheduling framework. Generalize audit coverage to every source-selected unit,
task and protected operation; an old Main-only report policy is insufficient.

Record Linux evidence and exact runtime assumptions; macOS remains independent
and nonblocking under the Oracle. Update specification, catalogue, compiler,
proofs, samples, roadmap and capability/support records together at delivery.
Then carry actual proof cost, limitations and unmet example needs into #422.
The [Ada 2022 profile definitions](../references/ada/2022/RM-D-13.html) and pinned
SPARK guide are the basis for that reassessment, not a presumption that every
Jorvik relaxation should be admitted.
