# Events

**Excluded from Silver: delay.** The combined form can delay a signal to a waiting peer, and a nonclearing entry can leave the flag set. The task requires the event to stay signaled until an explicit reset. The 100 ms mailbox sample clears Pending on Take and the combined form has no independent Reset operation. A 1000 ms period can express the demonstration's delay but leaves the reset requirement unmet.

## Language surface recorded by this assessment

Tasking.

## External effects

- **delay** (not allowed): The program must wait 1 second before signaling the event.

Initially assessed on 2026-10-15 against page revision 412774 of the [task](https://rosettacode.org/wiki/Events) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-18 by Codex through targeted source review; see the [review record](../../assessment-periodic-mailbox-20261218.md#events).
