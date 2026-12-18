# Metered concurrency

**Excluded from Silver: delay.** The timed mailbox offers one waiting caller and one operation per worker. The counting semaphore must expose its count and let each participant acquire, report, wait two seconds while holding a permit, and release. The timed caller waits before its only protected call.

## Language surface recorded by this assessment

Tasking, integers, loops, subprograms and packages.

## External effects

- **console output** (allowed): Each worker task must report that it has acquired the semaphore. Several tasks print, so the output operation has to be safe to call from more than one task.
- **delay** (not allowed): Each worker must sleep for 2 seconds while it holds the semaphore, then release it.

Initially assessed on 2026-10-15 against page revision 412921 of the [task](https://rosettacode.org/wiki/Metered_concurrency) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-18 by Codex through targeted source review; see the [review record](../../assessment-periodic-mailbox-20261218.md#other-tasking-assessments).
