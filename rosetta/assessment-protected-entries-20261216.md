# Protected entries and Rosetta, 2026-12-16

[Stage issue #577](https://github.com/berkeleynerd/silver/issues/577) ·
[Language rule](../language.md#protected-entry-barriers) ·
[Previous tasking review](assessment-static-tasks-20261215.md#review-of-the-remaining-tasking-candidates)

The `protected-entry-barriers` identifier covers a private Boolean
component, one protected procedure and one parameterless protected
entry. Each of the two workers calls its own operation. This adds a
way to wait to `static-protected-task-loops`. It leaves all 13 remaining
`tasking` assessments outside the supported set. The mailbox is a
language example. It supplies no new Rosetta solution.

## Where the new rule matters

- [Events](e/events/task.wiki) requires a manual-reset event and a
  signal after one second. A consumer can wait without polling. A null
  entry body can leave the flag set. The producer cannot delay the
  signal for one second. The [mailbox](../samples/static_task_mailbox/)
  instead clears its flag on consumption and makes no timing promise.
- [Metered concurrency](m/metered-concurrency/task.wiki) needs a
  counting semaphore. Each participating worker must acquire, report,
  wait two seconds and release. One waiting caller and one operation
  per worker cannot implement that sequence.
- [Mutex](m/mutex/task.wiki) needs separate acquire and release calls
  around each client's work. Automatic exclusion during a single body
  and waiting at the start of that body still leave no such interface.

## Other tasking assessments

The remaining ten requirements in the earlier review still apply.
[Active object](a/active-object/task.wiki) uses timed integration.
[Atomic updates](a/atomic-updates/task.wiki) needs parameterized bucket
transfers and observations. [Chat server](c/chat-server/task.wiki) needs
network I/O. [Concurrent computing](c/concurrent-computing/task.wiki)
requires randomized output. [Dining philosophers](d/dining-philosophers/task.wiki)
has five participants and multiple potential callers for a fork.
[Handle a signal](h/handle-a-signal/task.wiki) requires OS signal handling.
[Parallel calculations](p/parallel-calculations/task.wiki) cannot
perform its computations in parallel inside a single protected action.
[Rendezvous](r/rendezvous/task.wiki) requires output and propagation
of the empty-printer condition. [Sleep sort](s/sorting-algorithms/sleep-sort/task.wiki)
needs per-item tasks and delays. [Synchronous concurrency](s/synchronous-concurrency/task.wiki)
uses file I/O and requires both participants to finish.

The integration lead compared the captured tasks, coverage records and
the new grammar. Runtime model version and effort were unavailable for
independent verification. The earlier assessments retain their original
model and date. The three changed summaries record this review separately.
