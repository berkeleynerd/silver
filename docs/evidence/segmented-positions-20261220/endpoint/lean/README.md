# A terminating proof for the two guarded assignment checks

[Research #686](https://github.com/berkeleynerd/silver/issues/686) ·
[Lean definitions and proofs](Endpoints.lean) · [Receipt](receipt.txt) ·
[Replay](replay.sh)

**For this family a certificate can always be produced and checked.**
The input is a natural count and the fixed form of the
[State example](../../../source-cap-623-20261220/workload/README.md#the-concrete-completion-gap-for-635).
X and each cell start anywhere in 0 .. 9. In order, select the larger
of X and the next cell, then write that value back to the cell. If
the resulting X is below 9, check X + 1 against both 0 and 9.

* `produce` emits one numbered interval 0 .. 9 per join, a guard
  interval 0 .. 8, a shifted interval 1 .. 9 and both endpoint labels.
  `emit` recurses on the number of cells. No search or solver is used.
* `replay` consumes each input range and numbered join together. It
  checks containment of both possible values and the type bound for
  the copy. `check` verifies guard refinement, interval addition and
  both inequalities. It makes no call to `produce`. `coverage` requires
  one join per cell, then exactly the lower and upper labels in order.
* `check_sound` covers any accepted certificate and all inputs meeting
  its goal's premises. `automatic` proves that creation and replay
  succeed for every finite length with the specified premises, including
  zero. `for_all_lengths` proves the stored cells fit and both endpoints
  hold. `exact_image` realizes every result in 1 .. 9 by using all-zero
  cells and the desired result minus one as X.

## What do the two solver leaves mean?

After the outer input quantifiers and range premises, `nested` retains
each quantified Boolean flag and next integer X from the CVC5 tasks.
It represents the **positive** formulas whose negations were asserted.
`nested_iff` proves these implications equivalent to the sequential
update and a final guarded inequality. `state32` specializes the proof
to the two separate 32-cell conclusions. The model relies on sequential
access and distinct cells. A write to an unread cell, an alias or
interference can change the next value. No corresponding rule is used
here.

## Kernel-checked controls at 32 cells

| Change | Result |
| --- | --- |
| Wider shifted result 0 .. 9 | Replay accepts. This certificate still proves both conclusions. |
| First join omits 9, has index 2 or the last join is missing | Replay rejects each. |
| First cell can reach 10 | Replay rejects the proposed 0 .. 9 join. |
| Input X narrowed to 1 .. 9 | Interval replay accepts. `checkExact` rejects the altered typed goal. |
| Guard changed to `X < 10` or increment to 2 | Replay rejects each. X = 9 or 8 respectively, with all cells zero, violates the upper endpoint while satisfying the lower one (`upper_counterexample`). |
| Missing either endpoint or duplicating the lower one | Replay rejects each. |

Typed goal equality checks the supplied ranges, guard limit and increment.
The operation order and formulas are fixed by the model. The proof does
not parse Ada, bind identities to original bytes, check Why3 generation
or certify an SMT translation. It supplies no bound on physical proof
resources. Fresh production verification and its external premises
remain in force.

## Replay

Use a bootstrapped Linux checkout with two available guest CPUs and
the pinned Lean binary. This example uses the measured CPU mask.

```sh
D=$PWD/docs/evidence/segmented-positions-20261220/endpoint/lean
BIN=$(python3 -B scripts/dev.py paths --field lean)/bin/lean
OUT=$(mktemp -d)
taskset -c 0,1 python3 -B scripts/dev.py tool --task '#686' --jobs 2 \
  --workspace "$OUT" --input "$D/Endpoints.lean" --input "$D/replay.sh" \
  --input "$PWD/proof/Silver/AxiomAudit.lean" --input "$PWD/proof/lean-toolchain" \
  --input "$BIN" -- sh "$D/replay.sh" "$BIN" "$OUT"
```

Linux run `20261220T100824-e0e93917eb47` reserved two workers and ran
Lean 4.34.1 with two threads, serially, in a fresh output directory.
The managed tool phase took 5.033 seconds including startup, compilation
and audit. The wrapper came from checkout `90c2caa25f`, with the same
`scripts/dev.py` as baseline `3d0aa56420`. The research tree supplied
the model, pin and [project audit](../../../../../proof/Silver/AxiomAudit.lean).
The receipt lists those hashes, the separately installed Lean executable
and the assumptions for all 28 named theorems. The fresh audit of 246
declarations across the two imported Silver modules found only
`propext`, `Quot.sound` and `Classical.choice`.
