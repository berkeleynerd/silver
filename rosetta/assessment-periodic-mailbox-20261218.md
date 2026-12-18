# Periodic mailbox and Rosetta, 2026-12-18

The [1,388-byte sample](../samples/periodic_mailbox/) has a 100 ms producer,
one untimed consumer, and a null Main. The producer waits for each absolute
deadline outside the protected action, then calls `Signal`. The consumer
calls `Take` on the `Pending` barrier. `Take` clears `Pending` and a `Signal`
can coalesce with a signal already pending. The combined form is covered by
`periodic-protected-worker` (catalogue `periodic_protected_worker`) together
with `static-protected-task-loops` and `protected-entry-barriers`. Either
worker can be declared first, with the bodies in the same order.
[Language rule](../language.md#periodic-worker-and-absolute-delay) ·
[Integration issue #606](https://github.com/berkeleynerd/silver/issues/606)

If a consumer has queued and the producer opens the barrier, service runs
on the updated state before the lock is released and belongs to the consumer.
The first `Signal` may also precede the consumer's first call. Timing and
scheduling provide no guarantee that the consumer queues first or that
a particular signal will be delivered. At clock exhaustion the producer
stops calling `Signal`. The consumer may keep calling on an open barrier
or wait indefinitely. The language supplies no fairness or deadline guarantee.
A bounded observation of the silent sample cannot establish delivery.

## Events

[Events revision 412774](e/events/task.wiki) requires an event that stays
signaled until explicitly reset and a demonstration that waits one second
before signaling a waiting task. The demonstration requires no printing.
The admitted period can be 1,000 ms, and a consumer can wait on the Boolean
entry. A nonclearing entry can leave the flag set. The sample's `Take`
clears it. The procedure caller has only `Signal` and the entry
caller has only `Take`. An independent `Reset` is outside the combined
form, so the sample does not implement the manual-reset event.

## Other tasking assessments

- [Metered concurrency](m/metered-concurrency/task.wiki) needs a counting
  semaphore with acquire, release and count operations. Each participant
  reports acquisition, waits two seconds while retaining its permit, and
  releases the permit. The mailbox has one waiting caller and one operation
  per worker, and times its producer before it acquires the protected lock.
- [Active object](a/active-object/task.wiki) needs successive readings for
  trapezoid integration and concurrent clients that can set the input and
  query the result. Its test changes the input after two seconds and queries
  the result after another half second. The mailbox reads the clock once at
  activation and offers no client input or result interface.
- [Checkpoint synchronization](c/checkpoint-synchronization/silver.md)
  remains the existing two-procedure mapping. Both workers must participate
  in closing a round. The mailbox's timed signal and single pending flag
  preserve neither that round structure nor the same calls.

The review compared the captured tasks and previous assessments with the
original sample units and admitted grammar at `7da4ab194d`. It found zero
new complete Rosetta mappings. The live reviewer model and effort, token
count and cost were unavailable for independent verification.
The [December 16 entry review](assessment-protected-entries-20261216.md) and
[December 17 timed review](assessment-periodic-workers-20261217.md)
retain their original methods and model-setting evidence. The original task
attributions remain in `coverage.json`.
