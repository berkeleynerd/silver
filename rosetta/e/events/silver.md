# Events

**Excluded from Silver: delay.** A worker can wait on a private Boolean and the entry body can leave the flag set. The task also requires a one-second delay before the signal. Silver has no such delay in a worker.

## Language surface recorded by this assessment

Tasking, records and packages.

## External effects

- **delay** (not allowed): The program must wait 1 second before signaling the event.
- **console output** (allowed): Prints messages showing the task waiting for the event and then receiving it.

Initially assessed on 2026-10-15 against page revision 412774 of the [task](https://rosettacode.org/wiki/Events) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-16 by Codex through targeted source review; see the [review record](../../assessment-protected-entries-20261216.md).
