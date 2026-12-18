# Concurrent computing

**Excluded from Silver: clock, delay.** The three lines must appear in random order using real concurrency. The design uses three independently timed workers, value-dependent waits and a consumer that prints the arrival order. The periodic worker form supplies one fixed cadence and a single protected procedure.

## Approach

Use three library-level workers, one per word, with bounded pseudo-random delays and checked absolute wake times. Each reports its word to a protected buffer and then waits. Main prints the words in arrival order. About 45 lines.

## Proof obligations to watch

- **tasking**: Each worker must publish its word once to a synchronized buffer, then wait without reaching the end of its task body.
- **other**: A single output owner must consume all three reports without losing, duplicating or reordering them.
- **overflow**: A bounded interval still needs a checked addition to the start time and a defined outcome near the clock's upper limit.

## Language surface recorded by this assessment

Integers, integer division, ranged subtypes, packages and tasking.

## External effects

- **console output** (allowed): Main prints each of the three words on its own line in the order workers report them.
- **clock** (not allowed): This design uses the clock to seed the generator and set an absolute wake time for each worker.
- **delay** (not allowed): Workers wait for pseudo-random intervals before reporting their words.

Initially assessed on 2026-10-15 against page revision 415542 of the [task](https://rosettacode.org/wiki/Concurrent_computing) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-17 by Codex through targeted source review; see the [review record](../../assessment-periodic-workers-20261217.md#timed-task-assessments).
