# Events

**Excluded from Silver: delay.** The manual-reset event must stay signaled until an explicit reset. Its demonstration needs a one-second wait followed by a signal to a waiting peer. The periodic worker can delay a protected signal, while the Boolean entry package can wait on one. The task requires both in the same program, with an explicit reset operation.

## Language surface recorded by this assessment

Tasking.

## External effects

- **delay** (not allowed): The program must wait 1 second before signaling the event.

Initially assessed on 2026-10-15 against page revision 412774 of the [task](https://rosettacode.org/wiki/Events) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-17 by Codex through targeted source review; see the [review record](../../assessment-periodic-workers-20261217.md#timed-task-assessments).
