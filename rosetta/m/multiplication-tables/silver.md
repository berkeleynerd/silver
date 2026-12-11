# Multiplication tables

**Candidate: proofs likely to discharge automatically.** The complete 12-by-12 upper triangle includes its diagonal. A header and twelve rows each span 52 characters before LF. The focused original-source application run matched all thirteen lines against independently formatted numeric fields.

Position 80 in the [progression](../../progression.md#stage-1), in stage 1.

## Approach

Show takes a Cell_Value input and pads its Integer Image to a four-character field. Main prints the twelve column headings and row labels, writes four spaces when Column < Row, and calls Show on Row * Column from the diagonal rightwards. The zero-formal End_Row procedure finishes the header and every row. About 38 lines.

## Proof obligations to watch

- **range**: Row and Column each range from 1 through 12, so every row label, column heading and product passed to Show fits its Cell_Value formal (1 through 144).

## Language surface recorded by this assessment

Put without a newline, Integer range for loops, immutable Integer arithmetic, Integer image, named Integer subtypes, bounded components and scalar signatures, scalar guard refinement and local and package procedure runtime effects.

## External effects

- **console output** (allowed): Prints a header and twelve aligned upper-triangle table rows, each 52 characters wide before its line terminator.

Initially assessed on 2026-10-15 against page revision 414747 of the [task](https://rosettacode.org/wiki/Multiplication_tables) by claude-sonnet-5-5 at medium effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-04 by Codex through targeted source review; see the [review record](../../assessment-procedure-effects-20261204.md).
