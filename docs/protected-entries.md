# Protected entries and Boolean barriers

[Language rules](../language.md#protected-entry-barriers) ·
[Mailbox source](../samples/static_task_mailbox/protected_example.adb) ·
[Linux runtime qualification](evidence/protected-entries-570-20261216/repair584/README.md) ·
[Delivery plan](ravenscar-tasking-plan.md#protected-entry-delivery)

The parameterless entry has no data argument. The [scalar worker](scalar-workers.md)
uses the same single-caller service rules with an additional caller-owned
Integer result and a separate protected publication.

## A one-place mailbox

The [periodic mailbox](periodic-workers.md#waiting-consumer) uses the
same protected operations with an absolute wait before each producer
call. The following sample uses the untimed form.

In the [specification](../samples/static_task_mailbox/protected_example.ads)
`Gate` contains `Value` in `0 .. 100` and `Pending` initially false.
`Producer` loops on `Gate.Signal`. `Consumer` loops on `Gate.Take`.

`Signal` writes 42 and sets `Pending` only when the mailbox is empty.
The entry `Take when Pending` decrements a positive value and clears
`Pending`. The arithmetic guard keeps the decrement safe even if the
incoming value were zero. A value left in an empty mailbox is ignored.
The second cell is the barrier, so the example also tests the difference
between a Boolean's position among all components and its position among
Boolean components.

| Order of calls | What happens under the lock |
| --- | --- |
| Producer first | Signal leaves 42 and true. Further signals preserve that value. The next Take sees an open barrier and leaves 41 and false. |
| Consumer first | Take waits without changing either cell. Signal leaves 42 and true internally. The same protected action services Take and leaves 41 and false before release. |
| Consumer again before another signal | The empty mailbox queues that call. There is no second outstanding Take. |

The result of the first body can be internal to a protected action. No
other acquisition intervenes between opening a queued entry and serving
it. The producer can execute the body for a suspended consumer. The
consumer remains the caller and resumes its loop only after completion.
The operating system can delay either worker, including after unlock.
A silent executable staying alive cannot establish whether a transfer occurred by any
particular time. The sample harness checks persistence and external stop.

## Limits and safety

Use the [static task package](static-tasks.md) with the same original
source, operator, naming, scalar domain and initialization limits. Only
the second operation may be an entry. The specification declares it with
no parameters. Its body must name a private Boolean component directly
after `when`. Either Boolean initializer is valid. The barrier uses the
component's identity before body locals come into scope. Action bodies
are checked over their entire declared domains. Both may update the
barrier or leave it unchanged.

Covering two operations with at most two one-call loops assigns one
worker to each action. Either declaration order works. Main is null.
No package wrapper, getter, nested call, requeue, delay or other
acquisition path is available. In particular, no lock holder can block
on an entry. The finite package reader rejects an entry even if its
declaration and completion disagree. The procedure-only task form still
allows two workers on one procedure.

A closed entry waits outside the lock. A queued worker cannot make
another call until it returns, so at most one pending call is stored.
There is no per-call argument data. The other worker calls only the
procedure. That procedure can leave the barrier closed on every call.
A runnable worker need never be selected. The safety claim covers every finite prefix,
including activation and arbitrarily long waiting. It supplies no
fairness, eventual opening, throughput or deadline guarantee.

Ada [protected actions](../references/ada/2022/RM-9-5-1.html),
[entry calls](../references/ada/2022/RM-9-5-3.html),
[restrictions](../references/ada/2022/RM-D-7.html) and
[Ravenscar](../references/ada/2022/RM-D-13.html) govern execution.
The [SPARK tasking rules](../references/spark/16.1/docs/lrm/source/tasks-and-synchronization.rst)
include environment and transitive calls. The caller argument above depends
on excluding every such path at admission. Extending this rule to wrappers
would require a new caller analysis. See the
[assurance account](assurance.md#static-tasks-and-persistent-loops)
and [runtime assumptions](trusted-boundary.md#static-task-boundary).

## Review and tests

The [admission and queue review](evidence/protected-entries-570-20261216/admission-review.md)
covers `16370a91bf`. It found no blocking discrepancy in that scope.
[Finding #578](https://github.com/berkeleynerd/silver/issues/578) called
for direct coverage of the earlier finite analysis. The
[finite controls](../tests/test_static_task_inventory.py) now exercise
a direct call from Main and an indirect call through a package wrapper.
Each accepts an ordinary procedure and rejects an entry declaration,
an entry completion, or both. The new cases passed on Linux.

The initial catalogue comparison found that the command still printed
the earlier task rules. After the entry fields were added, the word
inventory check also required `entry` and `when`. Both corrections
passed the original comparison and word checks. The
[Rosetta reassessment](../rosetta/assessment-protected-entries-20261216.md)
keeps the broader tasking cases out of scope.

The [evidence review](evidence/protected-entries-570-20261216/policy-review.md)
of `9079377f19` identified three gaps in the independent Python audit.
The [follow-up review](evidence/protected-entries-570-20261216/policy-recheck.md)
checked the fixes at `989b319997`.

| Finding | Rejection control |
| --- | --- |
| [#579](https://github.com/berkeleynerd/silver/issues/579) | The first ALI end marker must be the exact footer even when both phases have the same corruption. |
| [#580](https://github.com/berkeleynerd/silver/issues/580) | A warning that changes an action's Effects requirement must obey the native identifier and diagnostic rules. |
| [#581](https://github.com/berkeleynerd/silver/issues/581) | Selected owners and Why identifiers must be ASCII before case folding. U+212A cannot substitute for `k`. |

All four owner substitutions passed the previous Python checker on
the mailbox evidence. The corrected checker rejected each one. Linux
build `20261216T025334-3a43d25d5e21` and the 133 tests in
`20261216T025403-0676041e2f7a` passed at the reviewed revision, including
both ALI readers and the genuine warning and mailbox controls.

The [ALI proof review](evidence/protected-entries-570-20261216/ali-proof-review.md)
found no blocking discrepancy at `4e63cf6be8`.
[Finding #582](https://github.com/berkeleynerd/silver/issues/582) asked
where caller uniqueness enters the argument. The
[census](../proof/Silver/StaticTaskAliCensus.lean) checks agreement with
a supplied worker list. The [source proof](../proof/Silver/StaticTaskSourceSafety.lean)
uses coverage of both actions to exclude two entry callers from an
admitted program. Matching reports for a hypothetical two-caller list
would establish agreement with that list alone.

The combined [`ali_entry_caller` theorem](../proof/Silver/StaticTaskProjection.lean#L155)
starts from the admitted source and a successful assessment of the
files observed for that job, with lexical layouts of the final streams.
Both ALI phase pairs agree. Main has no entry calls. The package records
the queue, and exactly the worker that can reach the entry has the
corresponding entry call. This holds in either worker order. The
[producer controls](evidence/protected-entries-570-20261216/README.md#what-the-evidence-establishes)
show why the queue operand alone cannot establish the bound.

The [closing review](evidence/protected-entries-570-20261216/delivery/closing-review.md)
identified [#583](https://github.com/berkeleynerd/silver/issues/583) in the run summary at `4897922e31`.
The export split the complete Lean scope into individual letters.
The corrected inventory preserves the scope and agrees with all 85
managed journals. This change leaves the proof inputs and results intact.

[Finding #584](https://github.com/berkeleynerd/silver/issues/584) concerned
an early wake while the entry was still closed. GNAT's original
`Single_Entry` path checked completion only before sleep. The underlying
primitive permits spurious wakeups. No application failure was observed.
The compiler now preserves the Ravenscar requirements using Jorvik with
seven explicit restrictions. With this configuration GNAT 16.1 selects
the general path. A pending caller checks again after every wake.
The procedure can signal completion before unlocking. Even if the caller
immediately resumes, its next call must take the lock before reusing its
record. A separate test link simulated four early returns and recorded
a fifth wait attempt by the same caller. The [runtime assumptions](trusted-boundary.md#static-task-boundary)
also cover the separate environment wait after Main.

## Delivery checks

The [current Linux evidence](evidence/protected-entries-570-20261216/repair584/README.md)
covers the configuration change, linked wait path, controls and validation
for [PR #576](https://github.com/berkeleynerd/silver/pull/576).
The [independent closing review](evidence/protected-entries-570-20261216/repair584/closing-review.md)
accepted the repaired implementation and its validation on Linux x86-64.

The first implementation of [#419](https://github.com/berkeleynerd/silver/issues/419) was
[`6318cbf5af`](https://github.com/berkeleynerd/silver/tree/6318cbf5af2a55f43e4c69158c95f31846c9aa85). The
[Linux delivery record](evidence/protected-entries-570-20261216/delivery/README.md) links the exact inputs, proof and regression
coverage, [implementation review](evidence/protected-entries-570-20261216/delivery/implementation-review.md) and
the remaining environmental assumptions.

On 2026-12-16 the [owner authorized the merge](session-memory.md#2026-12-16--merge-protected-entries-and-boolean-barriers).
The [merge commit](https://github.com/berkeleynerd/silver/commit/ba72ed470ea52eba6debdb3098852148e3127f49)
has the same tree as [`0abb8b207a`](https://github.com/berkeleynerd/silver/commit/0abb8b207a83ef6fc4ef543bd3b55882d8953198).
The Linux results and runtime qualifications therefore apply to the merged code.
