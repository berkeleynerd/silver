# Metered concurrency

**Excluded from Silver: delay.** The counting semaphore must let a worker acquire, report, delay two seconds and release. The single entry has one possible caller and each worker can call only one operation. Worker output and delay remain unavailable.

## Language surface recorded by this assessment

Tasking, integers, loops, subprograms and packages.

## External effects

- **console output** (allowed): Each worker task must report that it has acquired the semaphore. Several tasks print, so the output operation has to be safe to call from more than one task.
- **delay** (not allowed): Each worker must sleep for 2 seconds while it holds the semaphore, then release it.

Initially assessed on 2026-10-15 against page revision 412921 of the [task](https://rosettacode.org/wiki/Metered_concurrency) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-16 by Codex through targeted source review; see the [review record](../../assessment-protected-entries-20261216.md).
