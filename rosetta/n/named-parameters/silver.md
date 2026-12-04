# Named parameters

**Candidate: proofs likely to discharge automatically.** The noncommutative subtraction driver visibly binds actuals by formal name and distinguishes a wrong permutation. Keep accepts the entire declared Difference range, so nesting uses the callee signature rather than specializing the result from its body or actual values. Defaults and omission are optional in the task. The [current assessment](../../../rosetta/assessment-scalar-expressions-20261130.md) preserves the earlier review and separates its four-line evidence from the changed five-line sample and final validation.

Position 74 in the [progression](../../progression.md#stage-1), in stage 1.

## Approach

samples/rosetta_named_parameters.adb defines Subtract with explicit in Small formals Left and Right and a Difference result. Main calls it directly inside Integer Image positionally, in reversed named order, with a positional prefix and named suffix, and with the two values exchanged. A fifth line passes a nested named Subtract call to Keep. The exact labelled results are 2, 2, 2, -2 and Nested: 2. Every formal is supplied; optional defaults remain outside the capability. About 32 lines.

## Proof obligations to watch

- **overflow**: Small inputs span -100 .. 100; their difference spans exactly -200 .. 200 over all 40,401 input pairs and fits Standard.Integer and the declared Difference result subtype.

## Language surface recorded by this assessment

Small nonrecursive scalar functions, named scalar arguments, named Integer subtypes, bounded components and scalar signatures, Integer image and scalar expression calls.

## External effects

- **console output** (allowed): Main prints four Subtract association/order cases, followed by a nested named call through Keep.

Initially assessed on 2026-10-15 against page revision 411871 of the [task](https://rosettacode.org/wiki/Named_parameters) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-03 by Codex through targeted source review; see the [review record](../../assessment-scalar-expressions-20261130.md).
