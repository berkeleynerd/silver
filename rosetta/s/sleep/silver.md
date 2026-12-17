# Sleep

**Excluded from Silver: delay.** Main must read the duration, print before and after a single wait of that length, and exit. The periodic worker uses a literal period and null Main, with no application I/O.

## Language surface recorded by this assessment

Integers.

## External effects

- **standard input** (allowed): Reads the amount of time to sleep (e.g. in milliseconds) from standard input or an argument.
- **console output** (allowed): Prints "Sleeping..." before the delay and "Awake!" after it.
- **delay** (not allowed): Sleeps the main thread for the given amount of time.

Initially assessed on 2026-10-15 against page revision 413521 of the [task](https://rosettacode.org/wiki/Sleep) by claude-sonnet-5-5 at medium effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-17 by Codex through targeted source review; see the [review record](../../assessment-periodic-workers-20261217.md#timed-task-assessments).
