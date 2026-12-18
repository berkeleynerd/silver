# System time

**Excluded from Silver: clock.** The task must print the current system time in stated units. The only admitted clock read is the periodic worker’s initial deadline. The form supplies no conversion or path to output a time value.

## Language surface recorded by this assessment

Integers, string operations, records and packages.

## External effects

- **clock** (not allowed): The program has to read the current system time, for example through Ada.Calendar.Clock.
- **console output** (allowed): The program prints the time, with its units noted, to standard output.

Initially assessed on 2026-10-15 against page revision 415099 of the [task](https://rosettacode.org/wiki/System_time) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-17 by Codex through targeted source review; see the [review record](../../assessment-periodic-workers-20261217.md#timed-task-assessments).
