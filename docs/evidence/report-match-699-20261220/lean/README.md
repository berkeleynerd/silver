# Checked procedure names in Lean

[ReportMatch.lean](ReportMatch.lean) proves agreement for **any finite
lists of bytes**. It covers a local procedure in [standalone Main](../../../../src/silver_application_report_metadata.ads#L193-L217).
Source and report positions are one-based. The caller supplies the expected
positive owner and a declaration with that owner and a name span.

* `fits_iff`, `offset_bounds`, `read_exists` and `ready_bounds` justify
  the [probe's guards and accesses](../native/src/spelling.ads#L17-L47).
  A nonempty name has at most 4,096 bytes. The quoted field has seven more.
  With representable inputs and lengths at most `Integer'Last`, each final
  index fits its string. `last_position` allows a one-byte span starting
  at that limit. Checking `count - 1 ≤ size - first` after the lower and
  upper guards uses no one-past position. Lean's natural numbers impose
  no native length bound.
* `spells_iff_joined` proves the pointwise comparison equivalent to
  comparing the folded report slice with the folded concatenation of
  `"Main.`, the original name slice and `"`. The reverse implication
  derives the field width from equality. Only ASCII A through Z change.
  `quote_iff` shows that folding cannot hide an incorrect opening quote.
* `joined_iff_raw` proves equivalence to the [raw comparison](../../../../src/silver_library_reports.adb#L4007-L4019)
  with exact quotes, the expected length guard, and the interior compared
  byte by byte at `Exact_Prefix = 0`. Both sides use the proposed name
  guard. The [production procedure](../../../../src/silver_library_reports.adb#L1595-L1609)
  and [raw model](../../../../src/silver_library_reports.adb#L4078-L4084)
  still require the whole source to fit 4,096 bytes.
* `projected_iff_raw` lets the two reports and offsets differ. It assumes
  valid spans of equal width with every selected byte preserved, including
  both quotes. This compares an unescaped field directly. It does not
  decode JSON, select the field or prove that projection preserved it.

The link to [the SPARK contract](../native/src/spelling.ads#L35-L54) is
by inspection. Lean models each Ada Character by its byte position, each
lookup at first + j by a list lookup at first − 1 + j, and both quantified
ranges by strict upper bounds. The [native body](../native/src/spelling.adb)
has a separate proof against that contract. Lean checks no translation
from Ada. `same_name` proves that changing bytes outside a valid name
slice can leave every spelling result unchanged. Source identity,
declaration and owner provenance, coordinates, report coverage and
automatic discharge remain separate obligations.

## Replay

Use a bootstrapped checkout with the pinned Lean installation.

```sh
D=$PWD/docs/evidence/report-match-699-20261220/lean
BIN=$(python3 -B scripts/dev.py paths --field lean)/bin/lean
PROOF=$PWD/proof
OUT=$(mktemp -d)
taskset -c 0-2 python3 -B scripts/dev.py tool --task '#699' --jobs 3 \
  --resource-reason "host's eight-CPU allocation" --workspace "$OUT" \
  --input "$D/ReportMatch.lean" --input "$D/replay.py" \
  --input "$PROOF/Silver/AxiomAudit.lean" --input "$PROOF/lean-toolchain" \
  --input "$BIN" -- python3 -B "$D/replay.py" "$BIN" "$OUT" "$PROOF"
```

On Linux x86-64, 2026-12-20, both managed runs used three workers,
affinity 0–2, and serial Lean 4.34.1 invocations with `-j3`, warnings as
errors and fresh output directories. As in [#689](../../main-capacity-689-20261220/lean/README.md#replay),
the wrapper came from `90c2caa25f` (identical `scripts/dev.py` to
`5cffdebc36`), Lean from stage, and the pin and [axiom audit](../../../../proof/Silver/AxiomAudit.lean)
from the research checkout. Run `20261220T130534-3f98269404fb` stopped
on a missing inequality proof and unused simplifier argument in
`last_position` after 12.292 s. The [final replay](receipt.txt)
`20261220T130650-c8fe5c5a98ff` passed in 16.366 s including 4.926 s in
the tool phase. The fresh audit covered 107 declarations across the
model and audit modules. All 18 named theorems use at most `propext`,
`Quot.sound` and `Classical.choice`.
