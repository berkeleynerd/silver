# Synchronous concurrency

**Excluded from Silver: outside SPARK.** After the reader sends the file lines and receives the count, both concurrent units must terminate. Leaving a worker blocked after the exchange would violate that requirement.

## Language surface recorded by this assessment

Tasking, loops, integers, string operations and packages.

## Oracle conflicts

- **outside SPARK**: The reader and printer must both terminate cleanly, but SPARK requires the end of every task body to be unreachable under both Ravenscar and Jorvik.

## External effects

- **files** (allowed): The reading unit opens the file input.txt and reads it one line at a time.
- **console output** (allowed): The printing unit writes each line it receives to standard output, and the reading unit then prints the line count.

Initially assessed on 2026-10-15 against page revision 413078 of the [task](https://rosettacode.org/wiki/Synchronous_concurrency) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-13 by Codex through targeted source review; see the [review record](../../assessment-protected-objects-20261211.md#tasking-review).
