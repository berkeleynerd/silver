# Active object

**Excluded from Silver: clock, delay.** The scalar worker can compute privately before publishing to protected state. The active integrator needs successive clock readings, trapezoid updates for a time-dependent input, and callable methods to set the input and query the accumulated result. The demonstration also needs its own two timed waits.

## Language surface recorded by this assessment

Tasking and floating point.

## External effects

- **clock** (not allowed): The integrator reads the time of successive samples to calculate each trapezoid update.
- **delay** (not allowed): The test must wait 2 s with the sine input, then 0.5 s with zero input.
- **console output** (allowed): The demonstration can report the queried integral to show that it is approximately zero.

Initially assessed on 2026-10-15 against page revision 413970 of the [task](https://rosettacode.org/wiki/Active_object) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-19 by Codex through targeted source review; see the [review record](../../assessment-scalar-workers-20261219.md#active-object).
