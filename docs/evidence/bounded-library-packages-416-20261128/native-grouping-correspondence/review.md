# Independent arithmetic-grouping correspondence review

Accepted for integration with no blocking finding. The review covered HEAD
`299e14b2f5fed3f4b5d01948d23eb4f23d174788` and the eleven exact working-tree
inputs below. Fresh Lean validation remains required; this review does not
establish compilation or complete assurance.

The `review_grouping_correspondence` subthread was selected as GPT-6 Astra,
Max. Its live model and effort were not exposed and remain unconfirmed. The
available timestamped observation window was November 28, 2026, 17:28:45 through
17:31:36 UTC (171 seconds). Full task elapsed time, token usage and cost were
unavailable. No measurements are inferred.

## Findings and disposition

- Native commit `fe98c02480e9da43e04e50fc8416561e1bf9261e` adds exactly nine
  parenthesis pairs, preserving existing left association, operands and guards.
  All five native source hashes match the manifest and current files.
- The four new `.group` nodes wrap existing left children. Their evaluators
  return the enclosed value for arbitrary environments and interpreted calls.
  Scope traversal remains recursive; precedence and well-formedness checks
  remain intact.
- `packBody_meaning` retains arbitrary `SourceValue` inputs without a `Fits`
  premise. Both `validMetadata_meaning` theorems retain arbitrary interpreted
  primitives and every typed metadata value, including invalid and empty
  metadata. These equation modules and all three source bridges are unchanged
  from accepted handoff `c59269e9ca8da5744b955e25e8155b32ead4b24c`.
- All six complete specification/body token pins match actual native tokens.
  All 26 expected headers match, including the three changed `Pack` contract
  groups. Only parenthesis tokens changed in the handwritten pin/header lists.
- All four certificates match fresh in-memory generation byte for byte. The
  generator remains `7808394c0c09768b41ff050d76e4fb05b45c76dccc1a14cd535dfd0379dd176f`.
  Exactly four of the 36 bound source inputs changed. No generated-proof edits,
  inventory reductions or obligation suppression were found.
- Report-metadata and driver source remain outside existing direct Lean
  bindings. The runner captures both through its complete `src/*.ads` and
  `src/*.adb` inventory. The review makes no additional correspondence claim
  for those two files.

One nonblocking evidence correction was identified and fixed: the initial
source-bridge import counts omitted the unchanged meta import
`Silver.CertificateWitness`. The corrected [inventory](target-closure.json)
counts 113, 33 and 35 modules. Changed dependency lists and certificate coverage
were already correct. No proof input changed to resolve this finding.

## Exact reviewed inputs

The [before/after manifest](source-grouping.json), SHA-256
`ceda3e52fe8e061c28e35717cbf5b7a045b05a1edb18c3db5e9550ad29b92831`,
matches every reviewed file. Before bytes also match the accepted handoff above.
Paths below are relative to `proof/Silver/`.

| File | Reviewed SHA-256 |
| --- | --- |
| ApplicationUnitsBodyCertificate.lean | `2d694ee67312eed2a89f58e1e5f63d19a2ec7f8d9cdc1015a805380929b2bf3c` |
| ApplicationUnitsExpressions.lean | `5e1b1dabd7ed19ffc21c086bc2f8e8c737483ce23c281bf92ed1b51ee1e43632` |
| ApplicationUnitsSourceChecks.lean | `3110338cb573585facb98eabad0df64d3cd828f8aeeac60a1b60af6989e8de91` |
| ApplicationUnitsSourceShape.lean | `d53c3972f4a912a894487a21e8f613c16eb0ef624a0178d8c3ddd75a710f825c` |
| ApplicationUnitsSpecCertificate.lean | `9432000f2b8c1c200c405adc7a4a60ad132dbe5918116619baa6a9f76b8aad96` |
| FunctionBindingsNativeExpressions.lean | `2be5fa2090cc6079716d5d7779837aa806e3d066a10d37c925bb003a45409d34` |
| FunctionBindingsSourceChecks.lean | `6af980ead7562cb30af855e7e4d62b525e51b1c215f835e9f2a2d4883132e847` |
| FunctionBindingsSpecCertificate.lean | `82690d7afbb4e062dfd58cff83f51dbf3b331f8cab459e9dc5b95495406652ce` |
| ProcedureBindingsNativeExpressions.lean | `13bc030076c39932f415bbf1ef047b24dfff1048d1dbe815173f68f45de1dda2` |
| ProcedureBindingsSourceChecks.lean | `4893e3afcc3c2f6a33d184a2d743d4f6b4b5d45d0fa113d6576af3aee4d3bcef` |
| ProcedureBindingsSpecCertificate.lean | `99a9441bc154c5bc5af4917a5f0b65209e1d7fe1a4956669b6c80d5771c9ca30` |

## Outstanding validation

Run the three planned equation targets, then their three source bridges,
followed by the complete managed Lean/source/module/axiom/provenance checkpoint
and outstanding native gates. The review ran no Lean or GNATprove computation
and modified no files, caches, commits, GitHub records or CLI memory. Its live
harness goal was null. Subsequent results belong in the companion README and
retained run packets.
