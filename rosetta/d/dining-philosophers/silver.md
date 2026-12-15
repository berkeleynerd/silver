# Dining philosophers

**Excluded from Silver: delay, clock.** A fixed order for acquiring forks prevents circular wait among the five philosophers, but the two potential callers of each fork's entry exceed Ravenscar's limit of one. The design also needs clock and delay effects outside the current policy.

## Language surface recorded by this assessment

Tasking, enumerations, arrays, loops, integers, subprograms, packages and string operations.

## External effects

- **console output** (allowed): Each philosopher reports thinking, hungry, eating and leaving states as text lines.
- **delay** (not allowed): Eating and thinking take a random amount of time, so tasks must sleep for a duration chosen by a deterministic pseudo-random generator.
- **clock** (not allowed): This design reads the monotonic clock to calculate absolute wake times.

Initially assessed on 2026-10-15 against page revision 414157 of the [task](https://rosettacode.org/wiki/Dining_philosophers) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-13 by Codex through targeted source review; see the [review record](../../assessment-protected-objects-20261211.md#tasking-review).
