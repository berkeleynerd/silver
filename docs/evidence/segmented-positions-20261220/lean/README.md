# Positions and original bytes in Lean

[Research #684](https://github.com/berkeleynerd/silver/issues/684) ·
[Model](Positions.lean) · [Receipt](receipt.txt) · [Replay](replay.py)

**One bounded field eventually loses a position.** For a unit of length
`n`, distinguish bytes 0 through `n - 1` and EOF at `n`. If a code
in the inclusive interval `[lo, hi]` does this, `one_field_limit` proves
`n ≤ hi - lo`. The proof counts distinct codes even for an arbitrary
renumbering. With nonnegative signed 32-bit codes, a 2,147,483,648-byte
unit is already impossible (`nonnegative_signed32`). Using the negative
half too would still fail at 4,294,967,296 bytes. This necessary condition
makes no prediction of the first failure in an actual frontend.

**A segmented position works mathematically.** The caller supplies
distinct, stable unit and optional virtual instance numbers. For any
width `last + 1`, a natural block number and a bounded zero-based offset
identify the next byte or EOF. `index_locate`, `locate_index` and
`locate_injective` prove a bijection retaining the origin. `advance_correct`
and `exact_boundary` give the local successor, including EOF at offset
zero after a full block. `past_any_bound` works past every fixed index.

The [native experiment](../native/src/positions.ads) groups blocks.
`carry_correct` and `carry_group` show that counting groups and carrying
between fields gives the same successor for every positive pair of
widths. `signed_edge` instantiates eight bytes per block and 268,435,456
blocks per group. At the signed boundary the triple of group count,
local block and offset changes from `(0, 268435455, 7)` to `(1, 0, 0)`.
The model uses a natural number for chain depth. This calculation
requires no large file or physical allocation.

**Short reads preserve positions.** The cursor keeps the consumed,
unread and unfetched bytes in order. `step_preserves` maintains their
concatenation, position and window bound. Each refill moves a nonempty
prefix into an empty window. Each consumption advances once.
`step_decreases` uses unread length plus twice the unfetched length.
`partition_exists` covers every finite byte list, including the empty
one. `traverse_steps` realizes every legal partition with those steps.
`traverse_eq`, `scan_at`, `scan_bytes` and `scan_eof` identify every
tagged byte and the endpoint independently of short reads.

`same_observation` proves two completed traces coincide exactly when
both passes ended at EOF with valid chunks, the same origin and the
same bytes. A fault or invalid chunk cannot produce a successful
comparison. `changed_byte` rules out success for any differing byte
or differing presence at an index. The model takes each pass's
data and terminal event as inputs. It assumes faithful reads of the
intended file and eventual progress. It does not verify file selection,
concurrent changes between observations, scanner behavior, SPARK source
correspondence, allocation, reporting or preservation through compilation
and proof. No admission or tool-completion claim follows.

## Recheck

From a bootstrapped Linux checkout with the pinned Lean installation,
choose a fresh output directory and two allowed CPUs. The recorded
run used guest CPUs 0 and 1.

```sh
D=$PWD/docs/evidence/segmented-positions-20261220/lean
BIN=$(python3 -B scripts/dev.py paths --field lean)/bin/lean
OUT=$(mktemp -d)
taskset -c 0,1 python3 -B scripts/dev.py tool --task '#684' --jobs 2 \
  --workspace "$OUT" --input "$D/Positions.lean" --input "$D/replay.py" \
  --input "$PWD/proof/Silver/AxiomAudit.lean" --input "$PWD/proof/lean-toolchain" \
  --input "$BIN" -- python3 -B "$D/replay.py" "$BIN" "$OUT"
```

Linux run `20261220T100218-5f397b687b9f` checked the isolated model
with Lean 4.34.1, two workers reserved and two Lean threads per process.
The wrapper came from checkout `90c2caa25f` with the same `scripts/dev.py`
as baseline `3d0aa56420`. The proof, toolchain pin and
[project audit](../../../../proof/Silver/AxiomAudit.lean) came from the
research tree. The runner used a separate installed Lean binary and a
fresh private output directory. The receipt records the binary, inputs
and checker output. Across the two imported Silver modules the audit
checked 204 declarations, allowing only `propext`, `Quot.sound` and
`Classical.choice`. The replay also prints the assumptions of all 30
named research theorems. Earlier development attempts needed explicit
finite-offset simplifications and the reverse round trip for the large
numerals. Only the clean successful run receives credit.
