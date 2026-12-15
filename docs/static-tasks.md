# Static tasks and persistent protected calls

## Delivery scope

This is the design under validation in [draft PR #553](https://github.com/berkeleynerd/silver/pull/553).
The [current language](../language.md) remains the reference for published
support. The existing finite single-unit and package routes retain their
membership, termination and output guarantees.

A shared bounded counter is the smallest useful example. One worker calls
Increment repeatedly, another calls Decrement. Each checks the corresponding
endpoint inside the same protected action as its update. The workers can
also call the same operation. Neither the number of calls nor their relative
order is fixed. See the [three original programs and Linux results](evidence/static-tasks-547-20261215/README.md).

## Original units

The following schematic uses `P` for the package, `N` for the singleton and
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
  arrays, discriminants, entries, task-local declarations, nested tasks,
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
  selected call and no arguments. All declared procedures must be used.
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
  original units share the current 4,096-byte source and 63-operation lexical
  budget. No token, separator, annotation or runtime call is inserted.

The one-object, two-task and one-call limits are choices for this delivery.
They cover real contention with a single lock, a finite set of source call
sites and no caller-owned values crossing an acquisition. The
[capacity ledger](evidence/static-tasks-547-20261215/capacity.md) accounts for
both worker identities even when the target is shared.

## Execution and evidence

The [Ada single-task and body rules](../references/ada/2022/RM-9-1.html),
[activation](../references/ada/2022/RM-9-2.html),
[dependence and termination](../references/ada/2022/RM-9-3.html),
[protected actions](../references/ada/2022/RM-9-5-1.html),
[partition execution](../references/ada/2022/RM-10-2.html) and
[Ravenscar restrictions](../references/ada/2022/RM-D-13.html) apply together
with the [SPARK tasking rules](../references/spark/16.1/docs/lrm/source/tasks-and-synchronization.rst).
The compiler-owned project configuration selects Ravenscar and sequential
partition elaboration on both proof and build.

The initial component values are elaborated once in source order. All
library units finish elaborating before task activation. A worker can run
while another is still activating. The environment reaches Main only after
activation completes. Returning from the null Main leaves the partition
active because the workers never reach their ends.

Each worker requests the singleton, waits while it is busy, acquires it,
executes one terminating action on the state it finds and releases it
before returning to the loop head. An operation has no outgoing call,
copy-back or external event. Other workers cannot observe an intermediate
update. The [schedule relation](../proof/Silver/StaticTaskPrefix.lean) and
[history proof](../proof/Silver/StaticTaskHistory.lean) cover every finite
prefix, including arbitrarily long delays. They give neither fairness nor
deadlines. Completion of a particular waiting call depends on scheduling.

Each worker needs its own nontermination and ceiling proofs at its original
declaration, even if both choose one operation. The pinned producer compares
the conservative priority bound 97 with ceiling 97. The Linux runtime
default base priority is 48. The tested unprivileged configuration uses
ordinary mutex exclusion and Linux scheduling. A binder policy letter or
proved priority comparison does not establish privileged priority protection.
The runtime and deployment must supply successful creation, activation,
stacks, exclusion, memory and other resources described in the
[Linux evidence](evidence/static-tasks-547-20261215/README.md).
A bounded observation ends by an explicit external stop. It tests executable
persistence and cannot establish a particular interleaving or universal safety.
