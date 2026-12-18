# Active object

**Excluded from Silver: clock, delay.** The timed mailbox combines a periodic protected procedure with one waiting entry caller. The integrator needs successive time measurements for trapezoid integration, concurrent clients that set its input and query its result, and a separate timed test of the numeric result.

## Language surface recorded by this assessment

Tasking, floating point, enumerations, records, loops, subprograms and packages.

## External effects

- **clock** (not allowed): The integrator reads the current time to get t0 and t1 for each trapezoid step, and the test measures elapsed time.
- **delay** (not allowed): The test must wait 2 s with the sine input, then 0.5 s with zero input.
- **console output** (allowed): The integrated output S is printed to check that it is approximately 0.

Initially assessed on 2026-10-15 against page revision 413970 of the [task](https://rosettacode.org/wiki/Active_object) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-18 by Codex through targeted source review; see the [review record](../../assessment-periodic-mailbox-20261218.md#other-tasking-assessments).
