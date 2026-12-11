# Logical operations

**Candidate: proofs likely to discharge automatically.** The two-input printing procedure covers the task's full Boolean domain. Each of its four labelled lines matched the independently computed truth table in the focused original-source application run.

Position 79 in the [progression](../../progression.md#stage-1), in stage 1.

## Approach

Logical_Operations takes two Boolean inputs A and B. It calls the earlier Show_Boolean procedure to print both inputs and the results of A and B, A or B, not A and A xor B. Main calls it with (False, False), (False, True), (True, False) and (True, True). About 36 lines.

## Language surface recorded by this assessment

Scalar Boolean objects and expressions, Put without a newline and local and package procedure runtime effects.

## External effects

- **console output** (allowed): Logical_Operations labels its two Boolean operands and four results. Show_Boolean writes each value with Put, and Put_Line ends each line.

Initially assessed on 2026-10-15 against page revision 412885 of the [task](https://rosettacode.org/wiki/Logical_operations) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-04 by Codex through targeted source review; see the [review record](../../assessment-procedure-effects-20261204.md).
