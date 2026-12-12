# Singleton

**Candidate: proofs likely to discharge automatically.** The anonymous protected type supplies a single instance and every operation reaches that same object. The retained Linux compiler run checked, proved, built and ran the three original units with exact output. [Sample](../../../samples/rosetta_singleton) · [Assessment and sample evidence](../../assessment-protected-objects-20261211.md)

Position 1576 in the [progression](../../progression.md#stage-45), in stage 45, which adds library-level protected scalar objects.

## Approach

The package declares one library-level protected object of an anonymous type with an explicitly initialized private Integer and protected Set and Get operations. Main reads the initial value directly, writes and reads 42 through Store and Snapshot, then sets and reads the minimum Integer directly. Main prints each snapshot through Silver_IO.Put_Line. About 46 lines.

## Proof obligations to watch

- **tasking**: The protected tool route must account for the getter's implicit termination and the caller's priority-ceiling checks for the same object on direct and wrapper calls.

## Language surface recorded by this assessment

Bounded scalar library packages and original application units, bounded mutable Integer objects, Integer image and library-level protected scalar objects.

## External effects

- **console output** (allowed): Main prints 0, 42 and -2147483648 as Integer images after reading the same singleton through direct and wrapper calls.

Initially assessed on 2026-10-15 against page revision 413229 of the [task](https://rosettacode.org/wiki/Singleton) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-12 by Codex through targeted source review; see the [review record](../../assessment-protected-objects-20261211.md#staged-assessment--2026-12-12).
