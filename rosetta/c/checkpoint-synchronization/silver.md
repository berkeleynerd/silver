# Checkpoint synchronization

**Unlikely to prove automatically: tasking, overflow.** Real workers must synchronize repeatedly without losing a notification or counting a fast worker twice. The protected-object grammar excludes worker tasks and waiting entries.

## Approach

Use a fixed team of persistent workers and a protected checkpoint with separate arrival and departure entries under Jorvik. Each worker alternates the two calls. The last arrival opens departures and closes arrivals until the last departure resets the checkpoint. About 90 lines.

## Proof obligations to watch

- **tasking**: Ravenscar permits one protected entry per object and one distinct caller per entry, while this checkpoint uses two entries shared by all workers.
- **overflow**: Guard the count against the fixed team size on arrival and against zero on departure.
- **tasking**: Each worker must arrive exactly once per round, and no worker may start another round until the whole team has arrived.

## Language surface recorded by this assessment

Tasking, packages, integers, ranged subtypes, Boolean objects, characters, arrays, for loops, while loops and procedures.

## External effects

- **console output** (allowed): Main reports the observed phase of the checkpoint.

Initially assessed on 2026-10-15 against page revision 412050 of the [task](https://rosettacode.org/wiki/Checkpoint_synchronization) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-13 by Codex through targeted source review; see the [review record](../../assessment-protected-objects-20261211.md#tasking-review).
