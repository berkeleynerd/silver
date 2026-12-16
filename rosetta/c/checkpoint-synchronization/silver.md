# Checkpoint synchronization

**Candidate: proofs likely to discharge automatically.** The second arrival closes the round inside the same exclusive action as its work step, and an early worker can only poll until then. The task permits a fixed pair of workers, with progress conditional on continued acquisitions by both. [Sample](../../../samples/rosetta_checkpoint_synchronization/main.adb) · [Source transition review](../../assessment-static-tasks-20261215.md#what-a-round-does)

Position 96 in the [progression](../../progression.md#stage-1), in stage 1.

## Approach

Two single tasks repeatedly call their own protected step procedures. A worker with its ready bit set polls without changing state. Otherwise it flips its part bit and either marks its own arrival or consumes the peer's pending arrival to close the round. About 63 lines.

## Proof obligations to watch

- **tasking**: Exclusive protected actions preserve the one-arrival-per-round relation under every ordering of acquisitions, including repeated polling by an early worker.
- **tasking**: Each original task declaration needs a separate ceiling and nontermination witness for its unconditional protected call loop.

## Language surface recorded by this assessment

Bounded scalar library packages and original application units, library-level protected scalar objects, scalar Boolean objects and expressions and static tasks with persistent protected calls.

Initially assessed on 2026-10-15 against page revision 412050 of the [task](https://rosettacode.org/wiki/Checkpoint_synchronization) by claude-opus-5-5 at high effort; current confidence high. The inclusion policy is in `rosetta/coverage.json`.

Revised on 2026-12-15 by Codex through targeted source review; see the [review record](../../assessment-static-tasks-20261215.md#source-review--2026-12-15).
