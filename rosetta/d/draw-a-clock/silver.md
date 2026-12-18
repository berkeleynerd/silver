# Draw a clock

**Excluded from Silver: clock, delay.** The clock face needs visible redraws, synchronization with the current system clock and waiting between successive redraws. The periodic worker supplies a fixed cadence for a private protected action. It has no access to the civil-time phase or display needed by this task.

## Language surface recorded by this assessment

Integers, arrays, loops, subprograms, characters and string operations.

## External effects

- **console output** (allowed): Text-art clock face (e.g. a rotating second hand drawn with characters) printed to the console; text-based drawing is explicitly allowed.
- **clock** (not allowed): Must read the system clock so the displayed seconds agree with it.
- **delay** (not allowed): Must update once per second using a timer or delay rather than busy polling.

Initially assessed on 2026-10-15 against page revision 415031 of the [task](https://rosettacode.org/wiki/Draw_a_clock) by claude-sonnet-5-5 at medium effort, escalated from claude-haiku-5-5; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-17 by Codex through targeted source review; see the [review record](../../assessment-periodic-workers-20261217.md#timed-task-assessments).
