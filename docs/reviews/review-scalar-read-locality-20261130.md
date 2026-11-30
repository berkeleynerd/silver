# Scalar read-locality design review and response — 2026-11-30

Claude Fable 5.2 Max reviewed frozen
`e8f58dd39677c4aa338d2c8bab342bca1e7608f5` under the owner's authorization for
proof-design reviews. The [unaltered report](../evidence/scalar-expression-calls-444-20261130/external-read-locality-review/run/report.md)
and [execution record](../evidence/scalar-expression-calls-444-20261130/external-read-locality-review/execution.json)
retain the scope, prompt, applied settings, timing and reported usage. The
launcher confirmed Fable 5.2 / Max before submission, and every returned model
identity matched. The read-only run used Read/Glob/Grep, no subagents, Worca,
proofs, tests or shell tools. It completed in 948.123 seconds on guest CPU 4.
The CLI reported $12.4604616 at its list-price accounting; this is not an
independently measured charge or whole-team cost.

The reviewer found no false theorem, circular premise or mistaken identity in
the inspected helper chain. It confirmed the first-match frame identity, flat
effect collector, finite nested-call evaluation and earlier-prefix induction,
within their stated domains. It did not approve complete feature assurance:
the original-source, entry and caller integrations were explicitly unfinished.
Its limitations include no kernel/native execution and no line-level audit of
all native text/condition readers or of the ordinary summary-library path.

The following dispositions are the implementing lead's assessment, separate
from the report. All actions remain part of the authorized #444 delivery in
[#462](https://github.com/berkeleynerd/silver/issues/462) and
[#464](https://github.com/berkeleynerd/silver/issues/464), not deferred hardening
or a new language scope.

| Finding | Assessment and repair |
| --- | --- |
| F1, medium — fit-restricted package locality versus the ordinary caller's unconditional contract | Accept the missing bridge. The existing ordinary caller requires locality on arbitrary model frames, while the expression-function theorem promises original execution on fitting states/arguments. The package worker independently identified this before the report and is using the established capture-schema/loadSchema construction to define a total model function. Prove unconditional locality for that extension, then prove equality with the original reached execution and result typing on every fitting call. Preserve prior functions/procedures and their routine indices. This avoids strengthening the original execution contract merely by deleting premises; the total extension must never justify an actual admitted call outside its fit premises. The isolated elaboration is experimental, with a canonical focused audit and endpoint integration still required. |
| F2, low — watched coherence versus the unwatched mask used by native alias checks | Repaired at `c8b2d07cbc`. `ScalarCallReadEffectWatch` lifts watch independence through bindings, callees, inherited and mixed operands, and every written nested actual. Its `complete_watched_eq_unwatched` corollary equates the watched private-object bit with the ordinary input's mask bit at the same private declaration identity. Focused run `20261130T225405-3fc223bb332c` passes with a fresh axiom audit. This does not replace the pending actual-reader correspondence for values, parsing, flow and success. |
| F3, low — an arbitrary initializer list could read uncaptured private state | Accept the source-construction requirement. The actual package expression-function entry must select the immutable specification seeds and prove their empty private-read footprint. An arbitrary `List LocalInitializer` does not suffice. The package worker owns this with the original entry/layout proof; no generic locality theorem for arbitrary seeds is claimed. |

The report's remaining integration checks agree with the open delivery work:

- The actual relocated reader certificate must cover every watch, including a
  non-state local target. Derive matching parsed extent, values, flows and
  success, then connect the complete read mask to both native alias branches.
- Instantiate `OutputReadEffects.Checked` against the authoritative full-file
  tokens. Its proof is in the active isolated source run, not established by
  the reviewed snapshot's fragment checks alone.
- Derive the scalar-only package shape from the original header and concrete
  grammar at every nested occurrence. Generic readability or `PayloadFacts`
  does not exclude indexed components.
- Connect the completed prefix, native metadata and summary library in one
  routine-index space: completed count, kind, first formal, signature and
  stored read-summary coverage, preserved when appending a completion.
- Derive the concrete entry/name/schema/load/domain premises from source and
  initializer execution. Prove matched-reference qualifier agreement with the
  selected declaration row, and exact canonical native mask equality from the
  constructively materialized occurrence table.

No new Oracle premise, input-domain reduction, source substitution or report
allowance is selected. Keep full native and Lean/source/module/axiom assurance,
applicable regressions, Rosetta closure and independent implementation review
pending until the final integrated checkpoint. This design review and its
helper repairs do not make PR #466 merge-ready.

At delivery `e6494d6bb8`, F1's total capture-based extension and equality to
every fitting original invocation are checked, including unchanged earlier
function and procedure behavior (`ba64fa4c58`). F3 now has a checked locality
lemma for the concrete immutable specification seeds; construction of the
actual specification/private-frame entry remains pending. Concrete package
grammar shape is checked at every recursive depth and reached flow
(`73832f8146`), and prefix/native/library identities are aligned. These helper
results passed the stable six-target delivery run
`20261130T231957-3a311a67afe3`: 547 modules and 44,370 declarations, fresh axiom
audit, unchanged foundations. The original source/entry and full-reader joins
listed above still need completion; these findings are not closed merely by
the helper audit.

The F2 validation batched `ScalarCallReadEffectWatch` and the integrated
`ScalarInitializerSourceArrays`: 320 modules and 32,452 declarations, with the
unchanged three foundations, in 28.637 seconds reported by the Lean runner.
This also reconciles the seven existing dependency files that differ between
the initializer worker's earlier successful snapshot and delivery. The first
watch attempt used a congruence lemma unavailable in this Lean distribution;
the second reached the default conversion-depth limit for fixed native masks.
The repair uses an explicit two-mask congruence lemma and a local recursion
limit of 4096, without changing any statement or domain. Both failed attempts
remain failed in the managed evidence. Complete source/endpoint and feature-wide
validation remain outstanding.
