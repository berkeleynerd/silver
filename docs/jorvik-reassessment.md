# Can a Silver worker process a command?

**Recommendation on 2026-12-18 for [#422](https://github.com/berkeleynerd/silver/issues/422)**
— keep all seven restrictions and Sequential elaboration. The smallest
useful next language proposal is **one static worker receiving a scalar,
calling an ordinary user function outside the lock and publishing the
result**. It needs no wider scheduling profile. The owner has selected
the assessment only. [Compositional verification](https://github.com/berkeleynerd/silver/issues/601)
is the next authorized research task.

## What works today

The [static task grammar](../language.md#static-tasks-and-persistent-protected-calls)
allows one or two library-level tasks. An untimed worker repeats one
direct parameterless protected call. The [periodic mailbox](periodic-workers.md#waiting-consumer)
adds specific release logic to one worker. Its consumer can wait on a
Boolean, but cannot receive a value, assign a local, call a user function
or submit a result. The [finite protected form](../language.md#library-level-protected-scalar-object)
admits scalar arguments from Main or an ordinary package procedure,
both on the environment task. This support does not extend to workers.
A general-purpose worker here means an ordinary static
task with a computation in its body. Ada generic instantiation, task
types, runtime creation, dispatch and task rendezvous are separate.
Neither profile supplies dynamic task creation or task rendezvous.

A [1,802-byte Linux experiment](evidence/worker-computation-422-20261218/README.md)
isolated the gap. The [worker](evidence/worker-computation-422-20261218/src/protected_example.adb#L43-L52)
has two private integers and repeats the following body.

```ada
Gate.Take (Request);
Candidate := Decode (Request);
Gate.Claim (Candidate);
```

This is **Ada/SPARK outside Silver**. GNATprove passed 23 flow and
52 proof checks including runtime support. GNAT linked it with the
unchanged configuration. Silver accepted the existing mailbox control
and rejected these sources. The three-thread program was silent under
bounded observation. Neither the proof count nor that observation shows
that a particular command arrived or a player obtained the key.

## What the applications need

For [two-user chat and the MUD](../roadmap.md#playable-multiplayer-mud),
distinguish **queued data** from **tasks waiting on an entry**.
Two fixed sessions could call a protected procedure that offers a command
to a bounded inbox. One world worker calls the sole entry to take the
next command. Only that worker counts toward the entry caller bound.
The procedure can contend for the lock. It must return a defined full
outcome instead of waiting for space inside the action. A practical
two-producer version already exceeds today's two tasks and requires
more application storage and interfaces than the probe.

* **Chat.** A session needs bounded repeated input, identity, routing
  and its own output buffer. One possible policy is to disconnect a
  slow reader when that buffer fills. Never do blocking output under
  the world lock. Invalidate queued input, replies and in-flight work
  on disconnect. Match both slot and generation on publication and
  delivery, with safe exhaustion or proven quiescence before reuse.
  A stale reply must never reach a new occupant. A design with a
  blocking output consumer per slot may need more objects or entries.
* **World.** Let one worker serialize world changes. When two players
  race for a key, decode each request privately, then check the current
  session, location and key ownership and update together. A read
  followed by an unconditional write after releasing the lock would
  admit stale decisions. The probe only checks a player number and free
  ownership under the lock. It supplies synthetic commands, no sessions
  or movement. It gives no fairness or delivery guarantee.

Neither a larger task queue nor a richer barrier supplies text input,
transport, output failure semantics or larger programs. Keep those
decisions separate. Size realistic sources under the [authorized research
scope](session-memory.md#2026-12-18--integrate-the-periodic-mailbox-and-authorize-follow-up-research).
The production budget remains 4,096 bytes and 63 charged operators
shared across the three sources.

## Which restrictions earn their cost?

Silver [generates](../src/silver.adb#L221-L230) `Profile (Jorvik)` plus
seven restrictions restoring the [Ravenscar requirements](../references/ada/2022/RM-D-13.html)
and uses Sequential elaboration. [GNAT 16.1](../references/gnat/16.1/gcc/ada/libgnat/s-rident.ads#L575-L631)
keeps Pure_Barriers under Jorvik. The selected Boolean satisfies
both barrier rules. The
[#584 repair](evidence/protected-entries-570-20261216/repair584/profile-review.md)
selects GNAT's general entry completion loop, which rechecks after a
wake. Retain that path. A per-entry maximum of one can reselect the
single-entry shortcut. Keep the positive partition bound and check
generated code, binding and wake behavior on any configuration change.

[RM D.7](../references/ada/2022/RM-D-7.html) defines the independent
maxima and barriers. [SPARK 16.1 §9 rules 12–15](../references/spark/16.1/docs/lrm/source/tasks-and-synchronization.rst#L188-L250)
cover distinct callers, blocking and ceilings, unreachable task ends
and nonvolatile functions. The comparisons below use the standards
and pinned sources. Only the worker proposal above received a new
proof and link experiment.

| Possible relaxation | When it would help | Evidence required and decision |
| --- | --- | --- |
| More than one protected entry per type | Producers must wait for space on the same object where the consumer waits for data. | A second entry can keep one caller per entry. Model separate queues, every eligible selection, barrier rescans and service chains. Bound queue headers and work per locked action. Defer while an explicit full outcome suffices. |
| More than one queued caller per entry | Two session tasks must both wait on the same space entry. | A higher positive maximum can keep one entry. Ada overflow raises `Program_Error`. SPARK counts distinct tasks that may ever call that entry of that object, including indirect and environment calls, even if they take turns. Recompute transitive callers, bound live records and payloads, and check flow and both ALI phases. Defer while one worker alone takes commands. |
| Pure barriers beyond Simple | A comparison such as `Used > 0` could remove a redundant ready flag. | Jorvik allows selected scalar comparisons and Boolean combinations. Silver currently resolves one private Boolean, narrower than Simple. Model every evaluation under lock, including all reachable rescans, and prove effects, safety and discharge over full declared domains. Keep the flag for the one-slot case. |
| Relative delay | A worker needs a pause measured from finishing work. | It accumulates drift in a periodic loop and cannot time out an entry call. The current absolute release driver already serves periodic updates. Keep it until there is a distinct use and a qualified clock path. |

The differences matter even for small programs.

* [RM 9.5.3](../references/ada/2022/RM-9-5-3.html) and
  [D.4](../references/ada/2022/RM-D-4.html) give FIFO within a queue
  under the default policy. Selection between eligible queues is
  unspecified. Service repeats until no open entry has a queued call.
  [GNAT's scan](../references/gnat/16.1/gcc/ada/libgnarl/s-tasque.adb#L487-L521)
  and [service loop](../references/gnat/16.1/gcc/ada/libgnarl/s-tpobop.adb#L367-L421)
  cannot confer a portable priority or fairness guarantee. The
  [flow checker](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/flow/flow-analysis.adb#L6143-L6266)
  checks positive effective maxima. Keep a rejection control with one
  caller too many. SPARK checks the caller bound through flow analysis
  without generating a separate proof condition.
* A barrier cannot depend on an [entry formal](../references/ada/2022/RM-9-5-2.html#L169-L171).
  Exclude `E'Count`. Ada permits it in a pure barrier, but the pinned
  [SPARK attribute table](../references/spark/16.1/docs/lrm/source/language-defined-aspects-and-attributes.rst#L146)
  excludes it. An effects rule mentioning an attribute does not admit it.
* [Relative delay](../references/ada/2022/RM-9-6.html) uses `Duration`
  and is potentially blocking even for zero. Both profiles exclude
  `select`. SPARK [models a clock read](../references/spark/16.1/docs/lrm/source/tasks-and-synchronization.rst#L319-L329).
  Check [GNAT expansion](https://github.com/gcc-mirror/gcc/blob/releases/gcc-16.1.0/gcc/ada/exp_ch9.adb#L7744-L7771)
  for a Calendar dependency. The [Linux runtime](../references/gnat/16.1/gcc/ada/libgnarl/s-tpopmo.adb#L95-L112)
  adds a clipped interval to a fresh time sample. Scheduling delay can
  exhaust the headroom after an earlier guard. Re-establish horizon,
  rounding, blocking and clock effects before relying on that path.
  The [absolute wait argument](periodic-workers.md#clock-and-wait-contract)
  depends on an already-due target near the horizon. A fresh
  positive relative delay has no such target.
* Retain the other three exclusions. No command here requires implicit
  heap allocation, civil time or a group synchronization barrier.
  Allocation would need storage and failure bounds. [Calendar](../references/gnat/16.1/gcc/ada/libgnat/a-calend.ads#L36-L114)
  has operations outside SPARK and [Synchronous_Barriers](../references/gnat/16.1/gcc/ada/libgnarl/a-synbar.ads#L40)
  is SPARK Off. Neither resolves worker data transfer.

## Smallest useful language proposal

Keep the existing three original units, null Main, one object, a
feeder and one untimed computing worker. Allow three protected operations
in this composition. Give the entry one `out Integer` and the publishing
procedure one `in Integer`. Keep actions finite, call-free and
nonblocking. Admit private scalar storage with assignment before use on
every path. Use one ordinary, terminating package function taking and
returning `Integer`, with no external state, blocking or recursion.
Allow checked assignments, scalar tests and conditionals in that function.
Require its safety for every `Integer`, including invalid command codes.
The particular names, constants and game rule are examples.

This lets user code compute a value without holding the object lock.
Worker-side branching and state carried between iterations would need
joins for initialization, effect and range facts, including the loop
back edge. Defer them until a driver needs them. General procedures can
add transitive writes, blocking, aliases, multiple copy-backs and hidden
entry callers. Keep them, call wrappers, nested locks, timed combinations
and application I/O separate from this first proposal.

### Decisive checks before admission

1. **Recognize the original program.** Make the grammar, scope and
   binding checks decidable independently of solver success. Resolve
   every declaration, body, formal, local and ordered site in the actual
   bytes. [Resolve and Completions](../src/silver_static_tasks.adb)
   currently constrain calls to zero arguments and one target per
   worker. [Valid_Task_Entries](../src/silver_output_profile.adb) expects
   `when` immediately after the name. Check actual/formal types,
   initialization, shadowing, charges and the entire call graph.
   Reject a barrier bound to an entry formal, a narrower actual for
   `out Integer`, a read before assignment and unguarded `X + 1` at the
   top of the Integer domain.
2. **Preserve the returned value across interference.** By
   [RM 6.2](../references/ada/2022/RM-6-2.html),
   [6.4.1](../references/ada/2022/RM-6-4-1.html) and
   [9.5.3(11)](../references/ada/2022/RM-9-5-3.html), scalar copy-back
   takes place outside the protected action. Test this schedule on
   immediate and queued service. Take captures 101 and clears Pending.
   The feeder offers 102 before the worker resumes. The worker must
   still receive 101, compute 1 and call Claim under a fresh lock,
   preserving the pending 102. Model input evaluation before acquisition,
   caller-owned storage through blocking, completion visibility, resumption
   and copy-back, with no reliance on uninterrupted execution. Keep
   mandatory service under lock and allow indefinite waiting. Account
   for [notification before object unlock](evidence/protected-entries-570-20261216/repair584/README.md#linked-path-and-controls).
   A resumed caller can start private computation before it can acquire
   the object again.
3. **Prove composition.** Extend the [task state and steps](../proof/Silver/StaticTaskPrefix.lean)
   and [queue semantics](../proof/Silver/StaticTaskQueue.lean) with
   activation, private frames, program positions and pending results.
   Establish safety for every finite execution prefix in both declaration
   orders, including a peer running during activation. The [function
   theorems](../proof/Silver/ScalarFunctionComposition.lean) already cover
   checked definitions and discharge. The [protected call](../proof/Silver/ProtectedActionCalls.lean)
   and [copy-back](../proof/Silver/ScalarProcedureExecution.lean)
   results cover sequential reasoning. Prove their premises and connect
   them to the new concurrent steps. Check every action on the entire
   cell and formal domains, independently of the barrier or feeder.
4. **Account for every obligation.** The [report model](../src/silver_static_task_reports.ads)
   has two action owners. Extend it to cover all actions, the function
   and both workers. Reconcile the [observed producer distinctions](evidence/worker-computation-422-20261218/README.md#what-a-future-report-reader-must-distinguish)
   with original sites, effects, claims, both ALI phases, Why work,
   SPARK and SARIF. Remove or swap one call, dependency, initialization
   or range site in negative controls. Require complete coverage even
   when a helper produces no separate proof file. Re-establish
   [source correspondence](../proof/Silver/StaticTaskPhysical.lean),
   [exact duties](../proof/Silver/StaticTaskToolDomain.lean),
   [automatic discharge](../proof/Silver/StaticTaskToolPipeline.lean)
   and [delivery](../proof/Silver/StaticTaskDelivery.lean) under explicit
   tool assumptions. Stop if any required effect or check cannot be
   established automatically from the original units.
5. **Bound and validate the result.** Recompute application and report
   capacities, task and call frames, argument temporaries and lifetime,
   primary and secondary stack demand, queue records and service work.
   Check that [the generated result address](evidence/worker-computation-422-20261218/linked.txt#L50-L73)
   remains valid on immediate service and across every wake and return.
   Confirm the linked paths for both worker orders and delayed or early
   wakes. Keep proof and build on identical original units, runtime and
   configuration. Require focused complete-contract checks, applicable
   complete Linux native and Lean audits, regression, independent review
   and the usual language, catalogue, sample and Rosetta updates before
   claiming support. The [Oracle](../oracle.md) allows no user contracts,
   suppressed obligations or solver-dependent membership.

## What previous delivery cost

Selected successful Linux compiler checkpoints, rounded to seconds.
These figures measure managed time for the complete native invocation
in the conditions shown. They exclude design work and other invocations.

| Work | Checks | Workers | Seconds | Starting conditions |
| --- | ---: | ---: | ---: | --- |
| [#416 packages](evidence/bounded-library-packages-416-20261129/external-review-validation/native-full/README.md) | 21,905 | 8 | 15,633 | Warm cache and sessions |
| [#417 protected objects](evidence/protected-objects-508-20261211/integration-review/native-full-531.md) | 23,304 | 8 | 27,602 | Empty normal cache and sessions |
| [#418 static tasks](evidence/static-tasks-547-20261215/delivery/native-full-inventory.json) | 23,791 | 8 | 1,390 | Resumed with interrupted run's state |
| [#419 entries](evidence/protected-entries-570-20261216/delivery/native-full-inventory.json) | 23,863 | 4 | 36,975 | Seeded, before the [wait repair](evidence/protected-entries-570-20261216/repair584/README.md) |
| [#420 periodic worker](evidence/periodic-workers-586-20261217/delivery/native-full-inventory.json) | 24,040 | 3 | 33,324 | Reused state after a failed attempt and repair |
| [#421 mailbox](evidence/integrated-mailbox-602-20261218/delivery/native-full-inventory.json) | 24,069 | 6 | 5,207 | Seeded with 529,403 replies and 704 session pairs |

The [#421 delivery](evidence/integrated-mailbox-602-20261218/delivery/README.md)
also checked 3,049 Lean modules with a fresh axiom audit and ran 1,122
tests in 12,162 seconds. Work overlapped. Worker allocations, reuse,
earlier failures and changed proof contexts preclude a linear forecast.
The [mailbox capacity calculation](evidence/integrated-mailbox-602-20261218/capacity.md)
allows 87,746,735 projected bytes per report against 268,435,456 and
two primary stack requests totaling 4,259,840 bytes. Its queue carries
no arguments. Neither figure guarantees room for this proposal.

**Decision for the owner.** Is a single scalar receive, compute and
publish cycle worth selecting as the next tasking feature? It would
exercise the missing composition before adding session counts, larger
payloads or blocking producers. A separate decision would select any
implementation and its bounds. Meanwhile [#601](https://github.com/berkeleynerd/silver/issues/601)
can use this example to separate reusable function reasoning from
whole-program interference, caller and capacity checks.
