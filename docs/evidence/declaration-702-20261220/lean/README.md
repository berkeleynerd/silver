# Deriving defining occurrences in Lean

[Defining.lean](Defining.lean) proves that the model returns metadata
**exactly when the entire original parses** in the four-template subset.
The returned names refer to the defining occurrences. A caller supplies
no source positions. The result concerns arbitrary finite byte lists.
The [native reader](../native/src/defining.ads) separately needs one-based
strings of representable length, at most `Integer'Last`.

## What the proof covers

* `Gap` describes maximal whitespace and comment consumption. Only
  printable ASCII, HT, CR and LF are allowed anywhere, including comments.
  Space, HT, CR and LF are whitespace. `comment_pair` and `comment_body`
  show that after two hyphens, all bytes up to CR, LF or EOF stay inside
  the comment. The terminator is consumed. A second byte of CRLF is
  whitespace. The same rules apply before, between and after tokens.
* `Lexes` divides the original into these gaps and nonempty lexemes
  whose ASCII folds equal the specified words. A token starting with a
  letter, digit or underscore cannot be followed directly by another
  such byte. `scan_sound` and `scan_complete` prove equivalence with the
  scanner over suffixes. `pos_bounds`, `token_iff` and `cursor_eq` connect
  the consumed-byte cursor and pointwise tests to that scanner. The
  cursor stays in 0 through size. A successful token of length n at p
  occupies one-based bytes p + 1 through p + n. EOF needs no extra position.
* `occurrence` proves that **every** token's span fits, its selected
  original bytes fold to the expected token, and its last byte precedes
  all subsequent tokens. `slots` locates the procedure and formal at
  tokens 23 and 25, followed by `in out` at 27 and 28. Formal uses at
  34, 38 and 41 and the closing name and call at 50 and 59 cannot replace
  the definitions. List indices in Lean start at zero.
* `template_unique` uses the first byte after common token prefixes
  to distinguish Update from Step and X from Sum. `unique_spans` and
  `choose_iff` rule out conflicting positions or an earlier successful
  alternative. `read_iff` identifies the entire result, including Main
  as unit owner, procedure and formal number 1, formal owner 1 and
  input-output mode. These constants follow from the single declaration
  and fixed parameter syntax of this subset. `metadata_bounds` gives
  lengths at most six and three respectively.
* `rejects_stale` covers a difference anywhere between the retained and
  current bytes. `bound_iff_raw` composes the reader with the [#699
  theorem](../../report-match-699-20261220/lean/README.md) on a preserved
  quoted field. The caller's positive tag appears on both sides of the
  spelling comparison. It cannot authenticate a source or report.

The correspondence with [the native contracts](../native/src/defining.ads)
is by inspection. Lean collects all spans and selects two at the end.
The [SPARK loop](../native/src/defining.adb) saves those two slots as
it goes and rechecks their bounds. The proof uses no allocation or timing
model. It assumes stable, complete producer bytes and the intended
unescaped report field. It establishes no translation from Ada, general
admission, source provenance, report coverage or automatic discharge.
The [production dependency](../../report-match-699-20261220/dependencies/README.md)
and the 4,096-byte rule remain.

## Replay

From a bootstrapped checkout with three available CPUs, use a fresh
directory and include the previous experiment's Lean source.

```sh
D=$PWD/docs/evidence/declaration-702-20261220/lean
MATCH=$PWD/docs/evidence/report-match-699-20261220/lean/ReportMatch.lean
BIN=$(python3 -B scripts/dev.py paths --field lean)/bin/lean
PROOF=$PWD/proof
OUT=$(mktemp -d)
taskset -c 0-2 python3 -B "$D/tables.py"
taskset -c 0-2 python3 -B scripts/dev.py tool --task '#702' --jobs 3 \
  --resource-reason "host's eight-CPU allocation" --workspace "$OUT" \
  --input "$D/Defining.lean" --input "$D/replay.py" \
  --input "$PROOF/Silver/AxiomAudit.lean" --input "$PROOF/lean-toolchain" \
  --input "$MATCH" --input "$BIN" -- \
  python3 -B "$D/replay.py" "$BIN" "$OUT" "$PROOF" "$MATCH"
```

The separate [table check](tables.py) found agreement on all 66 slots
of all four alternatives in 0.031 s. It reads the current literal forms
of the native and Lean tables and compares them with a simple tokenization
of [`source(1)`](../../main-capacity-689-20261220/family.py), changing
only Update and X for the other variants. This is a Python consistency
check on these files. The scratch invocation supplied the research
checkout's evidence directory as the optional argument.

Linux x86-64 on 2026-12-20, affinity 0–2, three managed workers, serial
Lean 4.34.1 invocations with `-j3` and warnings as errors. As in
[#699](../../report-match-699-20261220/lean/README.md#replay), the wrapper
came from `90c2caa25f` with the same `scripts/dev.py` as `9b96dfa268`,
Lean from stage, and the pin and [audit](../../../../proof/Silver/AxiomAudit.lean)
from the research checkout. Each run used a private fresh output directory.

| Managed run | Seconds | Result |
| --- | ---: | --- |
| `20261220T132504-23b821a4dca4` | 16.834 | Eight lexical theorems passed |
| `20261220T132631-05b443870179` | 13.647 | Incorrect simplification of a span proof |
| `20261220T132731-16388f89c838` | 17.183 | Twenty theorems through template uniqueness passed |
| `20261220T132852-02b32f246545` | 13.631 | Invalid equality lemma in the metadata bounds proof |
| `20261220T133016-0108c5a3c0dd` | 17.343 | Final success including 6.008 s in the tool phase |

The [receipt](receipt.txt) records 31 named #702 theorems. The fresh
audit covered 339 declarations across the reader, matcher and audit
modules. Only `propext`, `Quot.sound` and `Classical.choice` appeared.
