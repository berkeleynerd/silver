# Function definition

**Candidate: proofs likely to discharge automatically.** Every product of two Factor inputs fits Product and Standard.Integer, independently of the selected examples. The sample outputs are 42, -42, 42, 0 and -1000000, with ordinary Integer Image formatting. This delivers a faithful sample mapping for an algorithm already expressible with a block body and temporary. The [assessment](../../../rosetta/assessment-scalar-expressions-20261130.md) records task fidelity, unchanged-source application evidence and the complete assurance and regression applicability checkpoint; it makes no claim about higher-order Function composition.

Position 35 in the [progression](../../progression.md#stage-1), in stage 1.

## Approach

Use samples/rosetta_function_definition.adb: define separate Left and Right explicit in Factor formals, with Factor ranging from -1000 through 1000, and Product from -1000000 through 1000000. The actual Ada expression-function body is is (Left * Right); no conversion, grouped formal declaration or hidden block body is needed. Main prints Multiply calls directly with Integer Image for positive, negative, zero and endpoint examples. About 17 lines.

## Proof obligations to watch

- **overflow**: The full product of Factor intervals [-1000,1000] lies within the declared Product interval [-1000000,1000000], including both signed endpoints.

## Language surface recorded by this assessment

Named Integer subtypes, bounded components and scalar signatures, small nonrecursive scalar functions, scalar expression calls and Integer image.

## External effects

- **console output** (allowed): The program prints the product of example arguments to show the function's result.

Initially assessed on 2026-10-15 against page revision 415026 of the [task](https://rosettacode.org/wiki/Function_definition) by claude-sonnet-5-5 at medium effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-03 by Codex through targeted source review; see the [review record](../../assessment-scalar-expressions-20261130.md).
