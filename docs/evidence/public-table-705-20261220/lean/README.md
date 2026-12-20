# Trivia changes and the production procedure table

[The transport theorem](Gaps.lean) allows independent changes to the
gaps before every token and after the last token of the [four #702
templates](../../declaration-702-20261220/lean/README.md). Keep the
**actual lexeme bytes** fixed. Each gap must scan as trivia up to the
next token, the token boundary must remain valid, and the file must
satisfy the ASCII alphabet check. The edited file need not be accepted
as a premise. An unterminated comment that swallows the next token or a
deleted separator joining two words violates these local conditions.

For token i, `move` proves that its first byte shifts by the change in
the sum of gap lengths through i. The equation uses addition on both
sides so shrinking a gap works too. Counts and original slices agree
byte for byte, including case. `transport` proves both reads produce
the same unit owner, ordinal, formal slice and in-out mode with the two
adjusted defining spans. It reuses the [#702 lexical derivation](../../declaration-702-20261220/lean/Defining.lean).
An edit still creates a new original. It gives no permission to use the
previous proof report.

## What is connected to production

1. [LayoutLexical](LayoutLexical.lean) proves agreement with the
   [production trivia semantics](../../../../proof/Silver/Lexical.lean#L73-L117)
   and `Compose.fixedAfter`. In particular, production leaves a comment
   terminator for the whitespace step. The remaining suffix is the same.
   [NameSlots](NameSlots.lean) proves `skipAt` and `nameAfter` recover
   the exact one-based start and exclusive end for all-letter names.
   The theorem covers the four procedure and formal spellings and Small.
2. [Entry](Entry.lean) recovers the IO context and both form headers.
   [Installation.direct](Installation.lean) uses the actual successful
   form selection to rule out the argument form and identify the public
   procedures with the direct pre-begin table. The successful production
   scan entails `Expressions.ValidText`, including the 4,096-byte gate.
3. [PublicTable](PublicTable.lean) reuses the current source checks,
   [worker results](../../../../proof/Silver/ScalarWorkerSingleEndpoint.lean)
   and [physical selector contracts](../../../../proof/Silver/ScalarInitializerSingleSourceAssurance.lean).
   `no_export` needs only those selector contracts and rejection. Both
   form positions must be zero, so the table is empty irrespective of
   any partial header or body. The accepted case retains the chosen
   compilation and its source-assurance theorem.
4. [Installation.install](Installation.lean) starts a successful
   `ProcedureBodyNative.declaration` with an empty prior procedure table
   at the cursor after token 21. It proves that both name spans from
   `Defining.read` occupy the installed table, with procedure 1 owning
   exactly formal 1 in input-output mode. It preserves the type record
   and actual completed effects. `type_end` accounts for array, scalar,
   qualification and Boolean alternatives. The header's failure branches
   eliminate a zero endpoint. The successful body is linked by
   [its current declaration and installation equations](../../../../proof/Silver/ScalarCallProcedureBodyNative.lean#L217-L309).

These steps leave a question about the *same* successful declaration
walk. To see it, apply `Installation.direct` and try to apply
`Installation.install` immediately. The former returns a positive
[whole declaration state](../../../../proof/Silver/ScalarInitializerMainSingle.lean#L32-L35).
The latter requires the procedure entry state after Small and a
positive [procedure dispatch](../../../../proof/Silver/ScalarInitializerMainWalk.lean#L173-L178).
The gap is identifying the actual intervening [choices](../../../../proof/Silver/ScalarInitializerMainChoices.lean#L56-L87)
and proving that Value leaves this table in place. The replay below
isolates those endpoints. Later checks of this link are separate.

## Replay through Installation

Start with a complete matching Linux Lean cache. Set CACHE to its
`.lake/build/lib/lean` directory. The following uses a bootstrapped
checkout with the proof workspace in the standard host location.

```sh
E=$PWD/docs/evidence
D=$E/public-table-705-20261220/lean
M=$E/report-match-699-20261220/lean/ReportMatch.lean
R=$E/declaration-702-20261220/lean/Defining.lean
P=$PWD/proof
CACHE=$PWD/.silver/linux-x86_64/proof/.lake/build/lib/lean
BIN=$(python3 -B scripts/dev.py paths --field lean)/bin/lean
OUT=$(mktemp -d)
taskset -c 0-2 python3 -B scripts/dev.py tool --task '#705' --jobs 3 \
  --resource-reason "host's eight-CPU allocation" --workspace "$OUT" \
  --input "$D/LayoutLexical.lean" --input "$D/Gaps.lean" \
  --input "$CACHE/Silver/ComposeAtomAdmission.olean" --input "$D/replay.py" \
  --input "$R" --input "$P/Silver/AxiomAudit.lean" --input "$P/lean-toolchain" \
  --input "$M" --input "$BIN" --input "$D/PublicTable.lean" \
  --input "$D/NameSlots.lean" --input "$D/Installation.lean" --input "$D/Entry.lean" \
  --input "$CACHE/Silver/ScalarWorkerSingleEndpoint.olean" \
  --input "$CACHE/Silver/ProcedureDeclarationHighSourceChecks.olean" \
  --input "$P/Silver/ScalarWorkerSingleEndpoint.lean" -- \
  python3 -B "$D/replay.py" "$BIN" "$OUT" "$P" "$M" "$R" "$CACHE" "$D/Entry.lean"
```

The [receipt](receipt.txt) records fresh checks of #699, #702, all six
#705 modules through Installation and the project axiom audit.
The final run used read-only links to production `.olean`, `.olean.private`
and `.olean.server` files, with no `.ir` links. It reused the stage
cache at `ac4519e3a9`. The repository revisions agree on the source,
proof and script trees with `58c6bc3fd7`. This is a fresh logical
assumption audit over cached imports, subject to the project's
[local artifact assumptions](../../../assurance.md#lean-checking-and-iteration).
It inspected 209,494 declarations in 1,579 Silver modules and found
only `propext`, `Classical.choice` and `Quot.sound`. The managed input
list names the fresh files and key imported modules. Cache provenance
is a separate check.

Linux x86-64, 2026-12-20, affinity 0–2, three reserved workers, serial
Lean 4.34.1 invocations with `-j3` and warnings as errors. The wrapper
at `90c2caa25f` has the same `scripts/dev.py`. The scratch run supplied
Entry from a separate directory. All attempts used private outputs.

| Managed run | Seconds | Result |
| --- | ---: | --- |
| `20261220T134759-f6858fdeb16c` | 44.773 | Five isolated gap theorems passed |
| `20261220T135036-910c2f12aec4` | 17.378 | Byte conversions, namespace conflicts and lexical proof errors |
| `20261220T135127-4e43081d2baa` | 16.778 | Index type inference in the fixed-token lemma |
| `20261220T135211-2a77eed3876a` | 28.610 | Lexical proof compiled, private workspace lacked a nested import directory |
| `20261220T135325-01d3e35c5fa9` | 42.849 | Name proof simplification and equality rewriting failed |
| `20261220T135446-00a991ccf1d6` | 32.896 | Selection, header, names and append passed |
| `20261220T135620-004b3c469841` | 32.470 | Installation passed with a premise on the type endpoint |
| `20261220T135756-d4a3197f0abd` | 25.934 | Qualification proof needed the same spelling for the source expression |
| `20261220T135853-dbc0b657a80b` | 42.694 | Direct selection and installation without that premise passed. Tool phase 31.133 s |
