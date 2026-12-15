# Handle a signal

**Excluded from Silver: delay, clock, processes.** The program must stop periodic output on SIGINT or SIGQUIT, report elapsed time and quit. A protected handler would need a permitted interrupt attachment and an available signal on the target, along with clock and delay operations outside the current policy.

## Language surface recorded by this assessment

Integers, loops, tasking, packages and records.

## External effects

- **console output** (allowed): Prints an increasing integer on each line, then the number of seconds the program ran.
- **delay** (not allowed): Waits about half a second between lines of output.
- **clock** (not allowed): Measures elapsed run time so it can report the seconds run when the signal arrives.
- **processes** (not allowed): Must catch the asynchronous SIGINT (or SIGQUIT) signal from the OS and respond to it in a defined way.

Initially assessed on 2026-10-15 against page revision 413188 of the [task](https://rosettacode.org/wiki/Handle_a_signal) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-13 by Codex through targeted source review; see the [review record](../../assessment-protected-objects-20261211.md#tasking-review).
