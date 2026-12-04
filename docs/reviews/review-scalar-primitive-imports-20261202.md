# Independent scalar primitive-import review — 2026-12-02

Review target: delivery `e627c53363`, followed by the corrected
`ScalarCallPhysicalPrimitiveImports.lean` blob `14560ef2af302d6236d9f0694768b913ef4229c7`
(SHA-256 `595da723073358d900c23af170dd9ed5e33a3fc4d67c42cb308fe3075aa671ba`). Reviewer: independent `444_native_domains`
subthread, selected GPT-6.2 Astra / Max. Runtime-confirmed settings, inspection
elapsed time and token/cost totals were not recorded. This was source inspection,
not a proof run or complete delivery review.

One actionable premise excess was found and corrected. The first repair used
`ScalarExpression.SourceBridge.InterpretedSource`, whose `Native.Equations`
requires an independent physical expression reader and array-attribute
interpretation. Neither is required by the three name/reference operations.
The correction uses the existing `HelperSourceBridge.InterpretedSource`, which
contains only native primitives and helper equations. Its corresponding three
lemmas prove the same full-domain reference and lookup results. No desired-answer
premise or new Silver restriction replaces the removed requirements.

The corrected source is accepted by this bounded static review. The two rendered
adapter Static postconditions match Ada at `silver_output_profile.adb`'s
`Skip_At` and `Name_After` declarations, including zero and end-plus-one cursors.
`actualSources` transports the already checked `candidate_adapters` through the
complete source shape. Zero follows the literal-zero arm; positive positions use
the interpreted trivia/identifier slots. Both lookup forms and `Read_Reference`
share one helper interpretation and retain their original name, cursor and
qualifier domains. Integer interval and lexical interpretations remain explicit
compiler-wide premises. No broad legacy parser interface is required.

The earlier leaf run `20261202T181318-1e8cc2b5c846` validates the broader first
version only. The corrected leaf, generic physical library and authoritative
source specialization still require their own managed validation. The separate
scanner acceptance-composition and representation-domain consumer repairs remain
outstanding; this review clears none of those scopes.

## Subsequent validation

The corrected leaf passed managed run `20261202T183715-77e70faa257e` on
Linux x86-64, with one automatic worker/thread on guest CPU 5. Its build took
11 seconds and its fresh axiom audit accepted 37,949 declarations in 6.691
seconds. The captured source matches the corrected blob above. This closes
the leaf validation item; generic physical-library and authoritative-source
consumers remain pending. The [delivery evidence](../evidence/scalar-expression-calls-444-20261130/README.md#review-repair-continuation--december-2-1846-utc)
retains the original managed record and log. This later proof result is distinct
from the static review described above.
