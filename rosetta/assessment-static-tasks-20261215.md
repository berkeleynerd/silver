# Checkpoint synchronization with two persistent workers

## Source review — 2026-12-15

This review for [#418](https://github.com/berkeleynerd/silver/issues/418) compares
the captured [Checkpoint synchronization task](c/checkpoint-synchronization/task.wiki)
at revision 412050 with the three original Ada units in
[the checkpoint sample](../samples/rosetta_checkpoint_synchronization/).
The program comprises 1,333 bytes and 63 lines. GPT-6.2 Sol at Extra High was
selected for the source review. The live model and effort were unavailable
for independent verification.

The task requires a race-free checkpoint. Nobody may start the next piece
until every worker has finished the current piece. A fast worker cannot
count twice in one round. Joining and leaving are optional. The captured
Ada example uses entries, random delays, membership changes and printed
reports. The task asks for the synchronization rule itself. Two fixed
workers meet its two-worker failure case, with a bit flip representing each
completed piece and the second arrival closing the round.

The earlier assessment in
`rosetta/assessment-protected-objects-20261211.md#tasking-review` considered
a Jorvik design with two entries. Its 2026-12-13 review was attributed to
GPT-6.3 Astra at Extra High, selected by the lead with the runtime setting
unverified. This sample uses polling under the compiler's
Ravenscar and Sequential configuration. The tradeoff is processor time
while a worker waits.

## What a round does

`Worker_A` repeatedly calls `Checkpoint.Step_A`. `Worker_B` calls only
`Checkpoint.Step_B`. Each call is an exclusive protected action on the
same object. A work step flips the caller's part bit, so the two bits give
the parity of each worker's completed pieces. The bits make work distinct
from repeated polling.

* A worker with its own ready bit set leaves all four bits alone.
* A worker that can do work flips its part bit. If the peer has yet to
  arrive it sets its own ready bit.
* If the peer has already arrived, the worker clears the peer's ready bit.
  The caller's own ready bit was already clear. The pair has now completed a
  round together and both workers may start a new piece.

The following table gives the complete transitions between protected actions.
A and B denote the two respective sole pending arrivals. A dash means that
both ready bits are clear.

| Before | After a call by A | After a call by B |
| --- | --- | --- |
| — | A, flip A's part | B, flip B's part |
| A | A, no work | —, flip B's part |
| B | —, flip A's part | B, no work |

At every completed action, let `r` count rounds completed so far for the
purpose of this argument. The counts of pieces completed by A and B are
`(r, r)`, `(r+1, r)` or `(r, r+1)` in the three respective rows. The initial
row is empty with `r = 0`. The table preserves the relation by incrementing
`r` exactly on return from a pending row to the empty row. No round counter
is stored in a bounded integer. Each part bit agrees with
the parity of its corresponding count.

An early worker only polls until its peer has caught up. The last arrival
clears the sole pending flag in the same action as its work step, so either
worker can arrive first in the next round. A preemption within an action can
leave physically intermediate values. Ada RM 9.5.1(3–6) excludes a second action on the object
until release. The table describes the boundaries, including when the last
worker to arrive immediately becomes the first in the next round.

| Calls to date | Pending | A part | B part | Rounds completed |
| --- | --- | --- | --- | --- |
| Start | — | 0 | 0 | 0 |
| A | A | 1 | 0 | 0 |
| A A | A | 1 | 0 | 0 |
| A A B | — | 1 | 1 | 1 |
| A A B B | B | 1 | 0 | 1 |
| A A B B B | B | 1 | 0 | 1 |
| A A B B B A | — | 0 | 0 | 2 |

This trace is derived from the source. The change of arrival order and two
repeated calls exercise both early-arrival cases. Each transition assumes
completion of that protected action. A schedule in which A alone completes
calls can leave the checkpoint pending forever. If both workers keep
completing calls, every pending round eventually closes. Progress depends on
both scheduling and successful acquisition of the lock. The example
serializes its work steps within the protected actions. Its checkpoint
applies to those two steps and the fixed pair of workers.

[Stage issue #554](https://github.com/berkeleynerd/silver/issues/554) tracks this assessment for [#551](https://github.com/berkeleynerd/silver/issues/551).

## Execution and observation

Main is a null procedure with a dependency on the package. The program
has no source-level output, clock reads or normal completion. Ada RM
H.6(9–12), 9.2(8) and 10.2(25) allow one worker to make progress before
another finishes activation. Once Main returns, the environment waits for
the persistent tasks.

The [sample manifest](../samples/manifest.json) specifies a bounded observation
of the executable with empty stdout and stderr. The Linux harness expects
an environment thread and two worker threads, then explicitly stops and
reaps the process. This tests executable persistence. The six source
transitions and the trace above establish the checkpoint property at
protected-action boundaries. The worker declarations are at lines 13 and 14
of `protected_example.ads` and each requires its own ceiling and
nontermination evidence. The [capability record](../docs/static-tasks.md)
describes the runtime assumptions and assurance for the admitted task form.

## Review of the remaining tasking candidates

The static inventory at `65ccb35a32` had 14 records with `tasking` in
`surface` or `features`. Checkpoint synchronization fits the bounded form.
The other 13 retain requirements outside it. Each path below is relative to
`rosetta/` and names a captured `task.wiki`.

| Task | Remaining requirement |
| --- | --- |
| Active object, `a/active-object` | Integrate a time-varying sine input, change it on a schedule and query a numeric result. |
| Atomic updates, `a/atomic-updates` | Supply bucket lookup and clamped transfers for a specified pair and amount, exercise both equalization and arbitrary redistribution, and display the total. The task permits a simple external debugger display. Two fixed calls alone do not exercise that API. No coherent display or complete transfer implementation is established here. |
| Chat server, `c/chat-server` | Accept and broadcast client messages over a network. |
| Concurrent computing, `c/concurrent-computing` | Print three strings in random order using concurrency. A scheduling race supplies no random-order specification. |
| Dining philosophers, `d/dining-philosophers` | Five philosophers eat and think for random durations. |
| Events, `e/events` | Signal a manual-reset event after one second and release a waiting worker. Polling without a clock cannot supply that interval. |
| Handle a signal, `h/handle-a-signal` | Handle an operating-system signal, time and print the run, then quit. |
| Metered concurrency, `m/metered-concurrency` | Acquire and report a counting semaphore, sleep for two seconds and release it. |
| Mutex, `m/mutex` | The assessed interface acquires and releases a lock around a caller's critical section. A protected action has automatic exclusion only for its own body. |
| Parallel calculations, `p/parallel-calculations` | Factor numbers in parallel across processors. These calculations would be serialized under the same lock. |
| Rendezvous, `r/rendezvous` | Synchronous printer calls must print complete lines and propagate Out_Of_Ink to the writer. |
| Sorting algorithms/Sleep sort, `s/sorting-algorithms/sleep-sort` | A task per item must delay by its key and emit its result. |
| Synchronous concurrency, `s/synchronous-concurrency` | Exchange file lines and a count, print them and terminate both activities cleanly. |

The neighboring draft `s/szymanskis-algorithm` calls for the specified
mutual exclusion algorithm and linear waiting. This checkpoint uses the
object's own exclusion. The assessment of `p/parallel-brute-force` retains
the task's sequential fallback because the available static task form has
neither concurrent output nor a route for Main to collect and display
results from active workers.

## Progression mapping

The `static-protected-task-loops` identifier records the fixed workers and
loop form. The sample also uses
`bounded-library-packages`, `library-level-protected-objects` and
`scalar-boolean-objects`. Each worker needs the applicable pinned task
witnesses, and Boolean assignments and tests keep the operation bodies
within the existing scalar rules. The broad `tasking` identifier continues
to track forms outside the supported fragment.
