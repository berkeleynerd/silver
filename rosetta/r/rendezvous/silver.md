# Rendezvous

**Excluded from Silver: annotations.** SPARK excludes native task entries, but the task permits implementing synchronous requests with other primitives. The printer must still propagate Out_Of_Ink to the writer once both printers are empty.

## Language surface recorded by this assessment

Tasking, string operations, characters, loops, subprograms and integers.

## Oracle conflicts

- **annotations**: When both printers run out of ink, Out_Of_Ink must propagate back to the writer across the program-defined Print call, which would require an Exceptional_Cases contract forbidden to Silver authors.

## External effects

- **console output** (allowed): The printers print each line to standard output one character at a time, labelled with the printer ID, and the writers report when they run out of ink.

Initially assessed on 2026-10-15 against page revision 412996 of the [task](https://rosettacode.org/wiki/Rendezvous) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-13 by Codex through targeted source review; see the [review record](../../assessment-protected-objects-20261211.md#tasking-review).
