# Static tasks and persistent protected calls

## Delivery scope

[#418](https://github.com/berkeleynerd/silver/issues/418) adds the
[static protected task form](../language.md#static-tasks-and-persistent-protected-calls).
The existing finite single-unit and package forms retain their membership,
termination and output guarantees.

In the [shared bounded counter](../samples/static_task_counter/main.adb)
one worker repeatedly calls `Increment` and another repeatedly calls
`Decrement`. Each protected action checks its endpoint before updating the
counter. Two workers can also call the same operation. The
[checkpoint synchronization sample](../samples/rosetta_checkpoint_synchronization/main.adb)
uses the protected object to ensure a worker advances only after its peer
has completed the previous step. The
[Linux producer evidence](evidence/static-tasks-547-20261215/README.md)
covers the single-worker, distinct-target and shared-target topologies.

The [mailbox](../samples/static_task_mailbox/protected_example.adb)
illustrates the entry variant with one procedure and one protected entry.
See [entry admission and service](protected-entries.md) for this extension.

The [periodic worker](periodic-workers.md) can run alone or with
one [waiting peer](periodic-workers.md#waiting-consumer). Its package
body imports `Ada.Real_Time`. Only the procedure caller retains an
absolute deadline and guards both the wait and the call. The one-call loop, absence of task
locals and unconditional acquisition rules below describe the untimed,
parameterless form.

The [scalar worker](scalar-workers.md) uses a different untimed body.
A private Integer receives the entry output. A second holds the result
of a pure function until a fresh protected call publishes it. The other
task can offer data between these two acquisitions. See the
[result lifetime and wake ordering](scalar-worker-runtime.md).

## Original units

The following procedure-only schematic uses `P` for the package, `N` for the singleton and
`T` for a task. The declaration and completion of a second task are optional.
The two lists have equal lengths and identical order. `Op` names the
operation chosen separately by each task. Each unit has exactly the shown
context and pragma.

```ada
package P is
   pragma SPARK_Mode (On);
   protected N is
      procedure Op;
      -- An optional second parameterless procedure
   private
      -- One or more initialized private scalar components
   end N;
   task T;
   -- An optional second single task
end P;

package body P is
   pragma SPARK_Mode (On);
   protected body N is
      -- One matching completion per declared operation, in order
   end N;
   task body T is
   begin
      loop
         N.Op;
      end loop;
   end T;
   -- The corresponding second task body when declared
end P;

with P;
procedure Main is
   pragma SPARK_Mode (On);
begin
   null;
end Main;
```

* Each single task declares one object of its anonymous type. No task types,
  arrays, discriminants, task entries, task-local declarations, nested tasks,
  allocators or dynamic creation occur. Every written name follows the current
  identifier rules. Task names are distinct ignoring case, cannot equal the
  package or object name and cannot hide Integer, Boolean, True or False.
  The body and closing identifiers match the declaration ignoring case.
* Only the singleton's initialized private scalar components persist as
  mutable application data. The [protected component and body rules](protected-objects.md)
  apply with an empty public constant and subtype environment, no formals
  and no ordinary package routines or package-body state. A procedure can
  have initialized invocation-local scalar objects. The private schema is
  checked over its full domains, including states other workers can produce.
* A worker has one unlabelled, unconditional loop with exactly one direct
  selected call and no arguments. All declared operations must be used.
  The call cannot be elided by a source guard. A procedure can itself decide
  to do nothing. No exit, return, exception handler, delay, I/O, explicit
  synchronization pragma or additional statement is available in a worker.
  Main has no local declarations or task interaction. An ordinary wrapper,
  getter or output-prefix acquisition cannot enter this grammar. This is
  the exclusion case of [#543 F3](ravenscar-tasking-plan.md#getter-observations-across-task-switches).
  A future extension with multiple observations must address interference
  between acquisitions.
* A malformed context, unmatched declaration or body, missing or extra
  statement, unresolved call, unowned operation or inconsistent unit
  boundary fails membership before invoking the prover. The three packed
  original units share the current 4,096-byte source and 63 arithmetic and
  concatenation operator limits. No token, separator, annotation or runtime
  call is inserted.

The one-object limit, two-worker maximum and one-call loop are Silver scope limits.
They cover real contention with a single lock, a finite set of source call
sites and no caller-owned values crossing an acquisition. The
[capacity ledger](evidence/static-tasks-547-20261215/capacity.md) accounts for
both worker identities even when the target is shared.

## Why the form is bounded

* **Lifetime and identity.** Named library objects give each worker one
  declaration, activation and lifetime for the partition. Task types,
  arrays, nested dependents and allocation would need a different account
  of instance identity, resource bounds and termination. The first form
  needs only two workers to exercise contention.
* **Ownership and control.** One lock protects all persistent application
  data. There is no package-body state, exported data or second lock to
  track across a task switch. A single call with no parameters leaves no
  worker-local values to carry between acquisitions. Additional statements,
  local control flow, getters and ordinary wrappers would require more
  program points and an account of interference between them. The
  [finite wrapper and rejection tests](../tests/test_static_task_inventory.py)
  check the boundary for [#543 F3](protected-objects.md#response-to-review-543).
* **Waiting and time.** Lock contention can delay a call. A [protected entry](protected-entries.md)
  may also wait indefinitely in a one-place queue.
  The [clock argument](periodic-workers.md) covers the timed caller.
* **Environment.** The [integrated mailbox](../samples/periodic_mailbox/)
  retains the default priorities and ceiling. The silent workers share
  no output stream. Explicit priorities remain outside the language.
  [#422](https://github.com/berkeleynerd/silver/issues/422) tracks the
  later Jorvik reassessment. This delivery does not select those extensions.

## Execution and evidence

The [Ada single-task and body rules](../references/ada/2022/RM-9-1.html),
[activation](../references/ada/2022/RM-9-2.html),
[dependence and termination](../references/ada/2022/RM-9-3.html),
[protected actions](../references/ada/2022/RM-9-5-1.html),
[partition execution](../references/ada/2022/RM-10-2.html) and
[Ravenscar restrictions](../references/ada/2022/RM-D-13.html) apply together
with the [SPARK tasking rules](../references/spark/16.1/docs/lrm/source/tasks-and-synchronization.rst).
The [compiler-owned configuration](protected-objects-report-capacity.md#producer-and-audit)
uses Jorvik with seven additional restrictions to preserve the Ravenscar
requirements. Proof and build both use sequential partition elaboration.
The [runtime boundary](trusted-boundary.md#static-task-boundary) distinguishes
the entry caller's wait from the environment task's wait after Main.

Declarations elaborate in source order. Ada permits different orders of
initialization subject to its dependencies. Each component has a separate
cell and an independent literal default. The model can therefore visit
them in declaration order with the same result for every permitted order.
See [RM 9.4](../references/ada/2022/RM-9-4.html) and
[RM 3.3.1](../references/ada/2022/RM-3-3-1.html).
All library units finish elaborating before task activation. A worker can run
while another is still activating. The environment reaches Main only after
activation completes. Returning from the null Main leaves the partition
active because the workers never reach their ends.

A worker requests the singleton and waits while it is busy. With only
procedures, each acquisition runs one terminating body before release.
An entry call can instead queue. A procedure that opens a queued entry
services it before release. The caller resumes its loop after completion. An operation has no outgoing call,
copy-back or external event. Other workers cannot observe an intermediate
update. The [schedule relation](../proof/Silver/StaticTaskPrefix.lean) and
[history proof](../proof/Silver/StaticTaskHistory.lean) cover every finite
prefix, including arbitrarily long delays. They give neither fairness nor
deadlines. Scheduling can delay any call. An entry caller can also wait
indefinitely for its barrier to open.

Each worker needs its own nontermination and ceiling proofs at its original
declaration, even if both choose one operation. The pinned producer compares
the conservative priority bound 97 with ceiling 97. The Linux runtime
default base priority is 48. The tested unprivileged configuration uses
ordinary mutex exclusion and Linux scheduling. A binder policy letter or
proved priority comparison does not establish privileged priority protection.
The runtime and deployment must supply successful creation, activation,
stacks, exclusion, memory and other resources described in the
[Linux evidence](evidence/static-tasks-547-20261215/README.md).
The sample harness invokes `silver check` and `silver compile`, audits the
reports against the original source snapshots, and observes the published
binary for one second. It checks both output streams and, on Linux, checks
for one environment thread and one thread per worker. It stops the process
group with SIGTERM and reaps the executable. The observation establishes
persistence for that interval under those conditions. The schedule and
history proofs establish the corresponding universal safety claims.

## Delivery checks

[PR #553](https://github.com/berkeleynerd/silver/pull/553) delivered the
implementation at [`337427a7f0`](https://github.com/berkeleynerd/silver/tree/337427a7f0e26aa8cf12694a4d8516839cdc107c).
The [qualification review](evidence/static-tasks-547-20261215/delivery/qualification-review.md)
accepted `0cc110e03f`. The published head `661efde86b` added the review and
its summary. The [December 16 merge](https://github.com/berkeleynerd/silver/commit/82b0d5d1a06e9c15aec09b521b3a89eaf641bca3)
preserved that tree exactly.

The [Linux evidence](evidence/static-tasks-547-20261215/delivery/README.md)
maps the five increments to their results. The [review dispositions](evidence/static-tasks-547-20261215/delivery/findings.md)
trace each material finding to its reviewed version, repair and issue.
The [independent source review](evidence/static-tasks-547-20261215/delivery/delivery-review-a17f.md)
found no blocking discrepancy on the documented domain at `a17fcdb8bf`.
The [repair review](evidence/static-tasks-547-20261215/delivery/repair-proof-review.md)
covers the subsequent change to the form reader's proof and its Lean
source correspondence.

The physical comparison uses the inherited worker interpretation and
contracts. A closed example and trace uniqueness remain separate questions
under [#542](https://github.com/berkeleynerd/silver/issues/542). The Lean
comparison uses normalized reports and reaches the publication request.
The shared SPARK policy checks the raw report. The independent audit
also examines Why and SARIF evidence. Successful publication still
requires successful filesystem operations.

The [independent admission review](evidence/static-tasks-547-20261215/admission-review.md)
covers the worker reader, its schedule semantics and the bounded
grammar at `6e7b4512df`. It prompted the clarification of initialization
order above. The reader must check all the bodies and the package footer.
Matching an operation name during one iteration is insufficient.
[Assurance](assurance.md#static-tasks-and-persistent-loops) ·
[Trusted runtime and producer](trusted-boundary.md#static-task-boundary) ·
[Rosetta assessment](../rosetta/assessment-static-tasks-20261215.md)

### Additional reviews of the published head

On December 15 the owner requested two static reviews of `661efde86b`.
Both inspected the same source and retained Linux evidence. Neither ran
builds, proofs or tests. Neither found a merge blocker.

- Antigravity selected Gemini 4 Carbon High at high effort (18 min 49 s).
  It returned no usage or cost data.
- Claude Code reported Fable 5.2, requested at maximum effort (31 min 15 s).
  It reported 3,456 input tokens and 186,852 output tokens. It also read
  18,638,677 tokens from cache and wrote 658,760 tokens to cache. The
  list-price estimate was $21.76.

The intervals overlapped. Effective effort and actual billing were
unavailable for both reviews.

The [projection](../proof/Silver/StaticTaskProjection.lean) assumes distinct
producer names. Neither review found a collision. Deriving distinctness
from source would strengthen the result. The [compilation contract](../proof/Silver/StaticTaskToolPipeline.lean)
uses both directions for exact trace correspondence. A separate safety
result could use just the compiled-to-source direction. These suggestions
leave the stated assumptions in place.

The [policy source proof](../proof/Silver/StaticTaskPolicySource.lean)
includes the worker branch of `Application_Check_Site`. For an
operator-reassociation advisory, the [raw audit](../src/silver_library_reports.adb)
checks the implementation file and positive coordinates. The
[independent checker](../scripts/check_evidence.py) also checks that the
location falls within a known action. Neither review
identified an affected producer output. The [real advisory examples](evidence/static-tasks-547-20261215/delivery/repair-cli.json)
passed separately. Adding them to routine regression remains a suggestion.
