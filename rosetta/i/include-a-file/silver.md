# Include a file

**Candidate: proofs likely to discharge automatically.** The original specification/body/Main sample faithfully demonstrates calling source from other files and prints exactly a leading space, 8 and LF. Its precise bounded-library-packages mapping and [delivery assessment](../../assessment-bounded-packages-20261122.md#delivery-checkpoint) retain task/source fidelity, complete native/Lean assurance and accepted regression coverage; the fresh manifest checks preserve all original unit bytes through proof/build and verify the exact output.

Position 41 in the [progression](../../progression.md#stage-1), in stage 1.

## Approach

The original specification, body and Main form a three-file application: Included exports Digit (0..9) and Twice, whose body returns (Value + Value), while Main assigns Included.Twice (4) to Result and prints it with Integer Image. The function checks its complete declared input domain, giving a sum in 0..18, and output remains in Main. About 20 lines.

## Language surface recorded by this assessment

Bounded scalar library packages and original application units and Integer image.

## External effects

- **console output** (allowed): Main prints the value returned by the separately compiled Included package's Twice function.

Initially assessed on 2026-10-15 against page revision 412843 of the [task](https://rosettacode.org/wiki/Include_a_file) by claude-sonnet-5-5 at medium effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-11-28 by Codex through targeted source review; see the [review record](../../assessment-bounded-packages-20261122.md).
