# Periodic workers and Rosetta, 2026-12-17

The [periodic worker sample](../samples/periodic_worker/) exercises one
static worker, one parameterless protected procedure and a null Main.
`Period` is a constant constructed by `Ada.Real_Time.Milliseconds` from
a canonical positive decimal literal from 1 through 2,147,483,647.
`Next` takes its initial value from a single `Ada.Real_Time.Clock` read.
Each iteration checks `Next <= Ada.Real_Time.Time_Last -
Ada.Real_Time.Seconds (15811200) - Period` before advancing `Next` by one
period. It then executes `delay until Next` outside the protected action
and calls the procedure. Overdue releases use the original schedule and
are processed one at a time when the worker runs. When the guard fails,
the worker spins silently with no further waits or actions.
[Capability record](../docs/periodic-workers.md)

The Rosetta identifier `periodic-protected-worker` corresponds to the
catalogue's `periodic_protected_worker`. The coverage policy allows the clock
and delay effects when their use fits this form. In particular, a successful
absolute wait is subject to the pinned timing-service assumptions. Scheduling
and lock acquisition determine when the procedure runs. The sample has no
I/O, protected entry, second worker, or fairness or deadline guarantee. It
adds a language example and zero complete Rosetta solutions.
[Delivery issue #590](https://github.com/berkeleynerd/silver/issues/590)

## Timed task assessments

| Captured task | Requirement beyond the periodic worker |
| --- | --- |
| [Events](e/events/task.wiki) | A one-second timed signal must release a waiting peer. The signal persists until explicit reset. This requires combining timed release with a waiting operation and a manual-reset interface. |
| [Active object](a/active-object/task.wiki) | The integrator takes successive time readings and exposes input and output methods usable while it updates. The test changes the input after two seconds, waits another half second and queries a numeric result. |
| [Metered concurrency](m/metered-concurrency/task.wiki) | Each participant acquires a counting semaphore, reports acquisition, waits two seconds while retaining its permit and releases the permit. The semaphore also exposes its count. |
| [Concurrent computing](c/concurrent-computing/task.wiki) | The assessed design uses three participating workers with independent random waits and a consumer that prints their words in arrival order. |
| [Sorting algorithms/Sleep sort](s/sorting-algorithms/sleep-sort/task.wiki) | The task accepts a list of non-negative integers. The assessed design needs one worker and a value-dependent delay per item, then collects and prints the results in time order. |
| [Nautical bell](n/nautical-bell/task.wiki) | The bell pattern needs the GMT or local civil-time phase at startup as well as the half-hour cadence and observable output. |
| [Draw a clock](d/draw-a-clock/task.wiki) | The task uses a timer or event to draw each second on a cycle that agrees with the system clock. It needs a display and a way to align it with system time. |
| [Metronome](m/metronome/task.wiki) | The metronome needs configurable tempo and beat pattern and visible high and low beats. In the permitted visual-only version, the observable beat display is still required. |
| [Sleep](s/sleep/task.wiki) | Main reads a duration, prints before and after a one-shot sleep of that length, then exits. |
| [System time](s/system-time/task.wiki) | A program must obtain and print the current system time in stated units. The worker deadline is local and has no conversion or output operation. |
| [Time a function](t/time-a-function/task.wiki) | Timings before and after a call must yield an elapsed value, preferably process CPU time. The worker takes a single initial monotonic sample. |

The rest of the [tasking inventory](assessment-static-tasks-20261215.md#review-of-the-remaining-tasking-candidates)
still needs independent facilities such as I/O, additional concurrent callers,
or a different protected interface. In the [entry assessment](assessment-protected-entries-20261216.md),
the timed signal was missing from the entry package. This increment supplies
timed signals in a separate form and leaves the combined scenario outside
both admitted forms. Relative delay remains part of the later Jorvik
reassessment. [Ravenscar plan](../docs/ravenscar-tasking-plan.md#periodic-worker-delivery)

The review compared the captured task descriptions and existing assessments
with the original sample units and the admitted worker shape. The integration
lead selected GPT-6.2 Sol at Extra High for this review. Live model version and
effort were unavailable for independent verification.
