# Events

**Excluded from Silver: delay.** The worker entry can wait on a Boolean flag, and its third protected operation is reached only as the receiving worker publishes the function result. A manual-reset event stays signaled until an independent, explicit reset. The demonstration signals a waiting task after one second. The scalar worker form has no timed release and the periodic mailbox form has no independent reset.

## Language surface recorded by this assessment

Tasking.

## External effects

- **delay** (not allowed): The program must wait 1 second before signaling the event.

Initially assessed on 2026-10-15 against page revision 412774 of the [task](https://rosettacode.org/wiki/Events) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-19 by Codex through targeted source review; see the [review record](../../assessment-scalar-workers-20261219.md#events).
