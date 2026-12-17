# Time a function

**Excluded from Silver: clock.** Timing a call needs a reading before and after the call, an elapsed-time calculation and output. The task prefers process CPU time when available. The periodic worker takes one initial monotonic reading and keeps its deadline private.

## Language surface recorded by this assessment

Integers, loops, subprograms and string operations.

## External effects

- **clock** (not allowed): The program reads a timer before and after the call, ideally the process's CPU time (as Ada.Execution_Time provides) or a monotonic clock, and works out the elapsed time.
- **console output** (allowed): It prints the measured time.

Initially assessed on 2026-10-15 against page revision 415064 of the [task](https://rosettacode.org/wiki/Time_a_function) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-17 by Codex through targeted source review; see the [review record](../../assessment-periodic-workers-20261217.md#timed-task-assessments).
