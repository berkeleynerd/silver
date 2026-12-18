# Nautical bell

**Excluded from Silver: clock, delay.** The bell rings a half-hour pattern aligned with GMT or local civil time. A written notice is permitted. Along with a fixed cadence, the task needs the civil-time phase and an output operation.

## Language surface recorded by this assessment

Integers, loops, subprograms and string operations.

## External effects

- **clock** (not allowed): The bell must sound at specific GMT times of day, so the program needs the current time.
- **console output** (allowed): The bell pattern is written as text, for example 'Two Bells Gone' or repeated 'bang' strings.
- **delay** (not allowed): A program that keeps emulating the bell waits until the next half-hour boundary.

Initially assessed on 2026-10-15 against page revision 413801 of the [task](https://rosettacode.org/wiki/Nautical_bell) by claude-sonnet-5-5 at medium effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-17 by Codex through targeted source review; see the [review record](../../assessment-periodic-workers-20261217.md#timed-task-assessments).
