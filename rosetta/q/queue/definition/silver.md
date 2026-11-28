# Queue/Definition

**Candidate: proofs likely to discharge automatically.** The two-cell implementation supplies FIFO push, pop and empty over the complete declared input/state domains, with explicit full-push refusal and handled empty-pop failure. Its driver checks the sequence [] to [11] to [11,22] to [11,22] to [22] to [22,33] to [33] to [] to []; this prepared mapping uses bounded-library-packages with scalar storage, and the [task/source assessment](../../../assessment-bounded-packages-20261122.md#delivery-checkpoint) records final feature assurance, regressions and closing review as pending.

Position 93 in the [progression](../../../progression.md#stage-1), in stage 1.

## Approach

The separate Queue specification exports Element (0..99), Push, Pop and Empty; its body holds two initialized scalar cells and Count (0..2), while Main drives the operations and prints their outcomes. Push appends at counts zero or one and reports False without changing a full queue; Pop initializes both outputs, returns and removes the oldest cell when present, shifts the second cell when needed, and reports False on an empty queue. About 85 lines.

## Language surface recorded by this assessment

Bounded scalar library packages and original application units, scalar Boolean objects and expressions and Integer image.

## External effects

- **console output** (allowed): Main prints initial/final emptiness, full-push and empty-pop outcomes, and the successful FIFO values 11, 22 and 33.

Initially assessed on 2026-10-15 against page revision 412985 of the [task](https://rosettacode.org/wiki/Queue/Definition) by claude-sonnet-5-5 at medium effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-11-28 by Codex through targeted source review; see the [review record](../../../assessment-bounded-packages-20261122.md).
