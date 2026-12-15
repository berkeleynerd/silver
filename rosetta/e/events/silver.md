# Events

**Excluded from Silver: delay.** A manual-reset event must release a waiting worker after a one-second delay. The example needs a delay and a continuation after notification, beyond the fixed protected call loop.

## Language surface recorded by this assessment

Tasking, records and packages.

## External effects

- **delay** (not allowed): The program must wait 1 second before signaling the event.
- **console output** (allowed): Prints messages showing the task waiting for the event and then receiving it.

Initially assessed on 2026-10-15 against page revision 412774 of the [task](https://rosettacode.org/wiki/Events) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-15 by Codex through targeted source review; see the [review record](../../assessment-static-tasks-20261215.md#review-of-the-remaining-tasking-candidates).
