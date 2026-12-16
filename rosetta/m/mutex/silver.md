# Mutex

**Unlikely to prove automatically: tasking, termination.** A worker can wait at a guarded entry. The assessed mutex requires each client to acquire and release around its own critical section. The one-call loop cannot express that sequence or multiple waiting clients.

## Approach

A protected mutex has a Boolean availability flag, a Seize entry that waits for availability and clears the flag, and a Release procedure that restores it. Two persistent workers exercise the API in bounded loops, with one reporting acquisitions, then wait. This shared entry would need a profile such as Jorvik. About 55 lines.

## Proof obligations to watch

- **tasking**: Ravenscar permits only one distinct caller of a given protected entry, while both workers here call Seize.
- **tasking**: Every successful acquisition must have a matching release by the owner, and the protocol alone cannot justify sharing unsynchronized data between tasks.
- **termination**: Ravenscar and Jorvik both require the end of each task body to be unreachable, so the workers must persist after a bounded demonstration.

## Language surface recorded by this assessment

Tasking, packages, Boolean objects, integers, for loops and procedures.

## External effects

- **console output** (allowed): One worker reports a successful acquisition before releasing the mutex.

Initially assessed on 2026-10-15 against page revision 412935 of the [task](https://rosettacode.org/wiki/Mutex) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-16 by Codex through targeted source review; see the [review record](../../assessment-protected-entries-20261216.md).
