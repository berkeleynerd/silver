# Atomic updates

**Unlikely to prove automatically: tasking, overflow, range.** The two transfer workers must preserve the total under every interleaving. The required bucket lookup and parameterized clamped transfers, plus the proposed concurrent snapshot reader, extend beyond the fixed protected-call loops and their scalar state.

## Approach

A protected object holds an array of 13 buckets, each with capacity equal to the initial total, and provides a getter, a snapshot operation and atomic transfers. Two persistent workers use local modular generators to pick pairs for equalization or arbitrary redistribution. Main repeatedly takes a snapshot and prints its total and bucket values. About 110 lines.

## Proof obligations to watch

- **tasking**: Computing and applying a transfer in one protected action keeps a competing worker from changing the balances in between.
- **overflow**: Guard the receiving bucket's available capacity and show from the initial total and preservation by each transfer that the capacity guard never limits a required transfer.
- **range**: Handle equal indices as a no-op and clamp the debit to the source balance before crediting the same amount to the destination.
- **overflow**: Bound the sum of all 13 bucket capacities by Integer'Last and guard each addition to the running display total.

## Language surface recorded by this assessment

Integers, integer division, modular types, ranged subtypes, arrays, for loops, while loops, procedures, functions, packages, tasking, 'Image of scalars and Put without a newline.

## External effects

- **console output** (allowed): Main displays the total and individual bucket values from one snapshot.

Initially assessed on 2026-10-15 against page revision 413337 of the [task](https://rosettacode.org/wiki/Atomic_updates) by claude-opus-5-5 at high effort; current confidence medium. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-15 by Codex through targeted source review; see the [review record](../../assessment-static-tasks-20261215.md#review-of-the-remaining-tasking-candidates).
