# Input loop

**Candidate: proofs likely to discharge automatically.** The finite reader can return complete printable lines and remember EOF. Consuming an unknown stream to exhaustion still needs unbounded repetition and handling of lines outside this reader’s payload and framing limits.

Position 1209 in the [progression](../../progression.md#stage-20), in stage 20.

## Failure paths to test

- **standard input**: end of input before the expected data, a line longer than the buffer, and bytes outside the accepted set.

## Approach

Read lines until EOF. The program need not echo the data. A finite loop around Read_Line can stop early but cannot cover every possible stream length. The general stream operation must also preserve the ability to continue after a line exceeds the discard budget. About 20 lines.

## Proof obligations to watch

- **length**: Define how to consume a line longer than a single buffer without mistaking its remainder for another line.
- **termination**: An unknown amount of data has no fixed iteration bound. Separate progress on returned input from blocking on the stream.

## Language surface recorded by this assessment

Bounded local line input, standard input and while loops.

## External effects

- **standard input** (allowed): The program reads standard input line by line until end of data.

Initially assessed on 2026-10-15 against page revision 412849 of the [task](https://rosettacode.org/wiki/Input_loop) by claude-sonnet-5-5 at medium effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-19 by Codex through targeted source review; see the [review record](../../assessment-line-input-20261219.md#input-loop).
