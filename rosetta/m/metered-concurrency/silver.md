# Metered concurrency

**Excluded from Silver: delay.** Concurrent units must acquire a counting semaphore, report, delay and release. The proposed waiting entry and worker output and delay require additional operations and effects.

## Language surface recorded by this assessment

Tasking, integers, loops, subprograms and packages.

## External effects

- **console output** (allowed): Each worker task must report that it has acquired the semaphore. Several tasks print, so the output operation has to be safe to call from more than one task.
- **delay** (not allowed): Each worker must sleep for 2 seconds while it holds the semaphore, then release it.

Initially assessed on 2026-10-15 against page revision 412921 of the [task](https://rosettacode.org/wiki/Metered_concurrency) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-15 by Codex through targeted source review; see the [review record](../../assessment-static-tasks-20261215.md#review-of-the-remaining-tasking-candidates).
