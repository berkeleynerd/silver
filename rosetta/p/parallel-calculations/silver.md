# Parallel calculations

**Unlikely to prove automatically: tasking, overflow, index, division, initialization.** The task requires parallel factorization across processors followed by a search of the results. The fixed worker form serializes all action bodies under one lock and supplies no result collection by Main.

## Approach

Use one library-level factorization worker per example number and a protected result store. Each worker guards the trial divisions, divisor increment and factor stores, publishes its result and then waits. Main waits for all six results, searches for the largest minimum prime factor and prints the winning number and factors. About 110 lines.

## Proof obligations to watch

- **tasking**: Separate workers must be able to run on multiple CPUs, publish their results safely and wait after reporting without reaching the end of a task body.
- **overflow**: The trial-division test K * K <= M and the increment K + 1 act on a loop-carried divisor, so they discharge only if a guard such as K <= M / K replaces the product and a guard against K reaching the type's upper bound comes before the increment.
- **index**: The factor count is loop-carried, so each store into the fixed 31-slot factor array needs a guard that the count is below capacity, leading to a visible rejection that real inputs never reach.
- **division**: M mod K and M / K discharge because K's subtype starts at 2.
- **initialization**: The protected result array has to be initialized by its declaration, and the main procedure must wait on a protected entry until every task has reported, so it reads only results that have been written.

## Language surface recorded by this assessment

Integers, integer division, ranged subtypes, Boolean objects, arrays, records, for loops, while loops, procedures, packages, tasking, 'Image of scalars and Put without a newline.

## External effects

- **console output** (allowed): The program prints the winning number and its prime factors.

Initially assessed on 2026-10-15 against page revision 414379 of the [task](https://rosettacode.org/wiki/Parallel_calculations) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-15 by Codex through targeted source review; see the [review record](../../assessment-static-tasks-20261215.md#review-of-the-remaining-tasking-candidates).
