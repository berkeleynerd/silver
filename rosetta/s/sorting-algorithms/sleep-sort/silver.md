# Sorting algorithms/Sleep sort

**Excluded from Silver: delay.** The assessed design uses a worker and value-dependent sleep for each input integer, then prints the integers in their observed order. The periodic worker admits one fixed-period task with a private protected action. It supplies no argument-driven delay, per-item workers or result collection.

## Language surface recorded by this assessment

Tasking, integers, arrays, loops, subprograms and string operations.

## External effects

- **arguments** (allowed): The non-negative integers to sort are read from the command line.
- **console output** (allowed): The sorted integers are printed.
- **delay** (not allowed): Each task sleeps for an interval proportional to its item's value before emitting it.

Initially assessed on 2026-10-15 against page revision 413043 of the [task](https://rosettacode.org/wiki/Sorting_algorithms/Sleep_sort) by claude-sonnet-5-5 at medium effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-17 by Codex through targeted source review; see the [review record](../../../assessment-periodic-workers-20261217.md#timed-task-assessments).
