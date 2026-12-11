# Tau function

**Candidate: proofs likely to discharge automatically.** Before candidate d, at most d-1 earlier candidates could have contributed to Count. The increment guard therefore preserves every divisor in the full 1-through-100 domain. The focused original-source application run matched one labelled line per input against an independent enumeration of its positive divisors.

Position 73 in the [progression](../../progression.md#stage-1), in stage 1.

## Approach

Tau scans Divisor from 1 through N and counts exact divisors under Count < 100. The input-only procedure Show takes N in 1 through 100 and prints N and Tau(N) using Integer Image and Put_Line. Main calls Show for all one hundred inputs in order. About 30 lines.

## Proof obligations to watch

- **range**: Count < 100 narrows the pre-increment value to 0..99; the candidate-prefix argument establishes that the guard never truncates the true divisor count.
- **division**: Every executed divisor lies in the positive range 1..N, excluding a zero modulo divisor.

## Language surface recorded by this assessment

Named Integer subtypes, bounded components and scalar signatures, small nonrecursive scalar functions, bounded mutable Integer objects, Integer range for loops, interval-checked Integer division, scalar guard refinement, Integer image, scalar expression calls and local and package procedure runtime effects.

## External effects

- **console output** (allowed): Prints the positive-divisor count for every required input 1..100, one labelled line per input.

Initially assessed on 2026-10-15 against page revision 413079 of the [task](https://rosettacode.org/wiki/Tau_function) by claude-sonnet-5-5 at medium effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-04 by Codex through targeted source review; see the [review record](../../assessment-procedure-effects-20261204.md).
