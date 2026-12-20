# Conditional source positions in Lean

[Discovery.lean](Discovery.lean) takes a list of byte lengths, one per
distinct retained buffer in load order. The [source analysis](../discovery/README.md)
explains the interpretation. The [process observations](../replay.py)
supply the lengths independently.

* `extent_spec` proves that q(n) = 4096 × (floor(n/4096) + 1) is the
  least aligned extent containing all n bytes and the following EOF.
* `file_iff` covers length conversion, EOF addition and the block index
  and both loop increments at **every** occupied aligned block.
  For aligned L, these fit exactly when L + n ≤ 2,147,479,551.
  `advance_fits` also covers the addition before dividing to align
  the next file, including its intermediate result.
* `retained_iff` proves by induction that the position tests on an
  arbitrary sequence are equivalent to fitting the sum of its extents
  plus the aligned initial position in 2³¹−1. From zero, `main_iff`
  gives an equivalent test on the prefix and Main's unrounded length.
* `extra_byte`, `translation_paths` and `two_paths` explain the observed
  changes. At temporary directory lengths 811 and 812 the translation
  configuration sizes were 8,191 and 8,192. At 1,097 and 1,098 both
  native configurations made the same transition. Main's native start
  moved from 20,480 to 28,672. The 4,096-byte Main itself costs 8,192.
  `shifted_witness` distinguishes the failed EOF sum at the former limit
  from the failed final advance one byte above the new limit.

The proof assumes the path order, reuse, lengths, lifetimes and signed
arithmetic model. It does not establish that a directory length determines
a configuration length, that the tools implement the model, that physical
storage or complete reads are available, or that proof and build succeed.
No Silver admission rule follows.

## Replay

From a bootstrapped checkout with the pinned Lean toolchain, use an empty
output directory and four available CPUs. The recorded affinity was 0–3.

```sh
D=$PWD/docs/evidence/main-capacity-689-20261220/lean
BIN=$(python3 -B scripts/dev.py paths --field lean)/bin/lean
PROOF=$PWD/proof
OUT=$(mktemp -d)
taskset -c 0-3 python3 -B scripts/dev.py tool --task '#689' --jobs 4 \
  --workspace "$OUT" --input "$D/Discovery.lean" --input "$D/replay.py" \
  --input "$PROOF/Silver/AxiomAudit.lean" --input "$PROOF/lean-toolchain" \
  --input "$BIN" -- python3 -B "$D/replay.py" "$BIN" "$OUT" "$PROOF"
```

The initial stage-only attempt `20261220T121613-a42caeeceaa7` stopped
before Lean because that checkout lacked the native toolchain required
by the wrapper. Following [the earlier isolated check](../../segmented-positions-20261220/lean/README.md#recheck),
the Linux runs used the managed wrapper from `90c2caa25f` (same
`scripts/dev.py` as `b9573eb21a`), stage's Lean 4.34.1 and the research
tree's unchanged pin and [audit](../../../../proof/Silver/AxiomAudit.lean).
Each used four reserved workers and serial Lean invocations with four
threads, warnings as errors and a fresh private output directory.
Run `20261220T121642-d47aa29ced22` passed the initial 14 theorems.

The [final receipt](receipt.txt) comes from `20261220T121745-1afe0615b6cf`
on 2026-12-20. The managed run took 16.548 seconds, including 4.752
seconds for the tool phase. All 17 named theorems passed. The fresh audit
inspected 66 declarations across the two Silver modules and found only
`propext`, `Quot.sound` and `Classical.choice`. The receipt includes
SHA-256 digests of the Lean executable and all four source inputs.
