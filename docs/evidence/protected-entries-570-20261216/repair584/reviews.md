# Additional reviews and disposition for #584

[PR #576](https://github.com/berkeleynerd/silver/pull/576) ·
[Blocking finding](https://github.com/berkeleynerd/silver/issues/584) ·
[Repair evidence](README.md) · [External review receipts](review-receipts.json)

## Original review target

Both reviewers received the same read-only export of
[`8ef607ef83`](https://github.com/berkeleynerd/silver/tree/8ef607ef83ca21f29d977a660ff6bac1a76be192),
implementation `6318cbf5af`, based on `9dfe91205c`. The manifest covered
4,090 files including 3,714 source files, selected changes, decompressed
controls, native reports and journal extracts. Post-review hashes matched.
These were static reviews. Neither ran the validation tools or had the
full source of the tasking primitive.

| Review on December 16 UTC | Selection and reported settings | Elapsed | Result |
| --- | --- | ---: | --- |
| Claude CLI | Fable 5.2 Max selected. The CLI reported `claude-fable-5-2`. Effective effort unconfirmed. | 1,802 s | No confirmed defect. U1 identified the missing premise for a one-shot wait. |
| Antigravity CLI | Gemini 4 Carbon High selected. The CLI confirmed forwarding the selection. Backend model and effective effort unconfirmed. | 1,076 s | No confirmed blocker. Reviewed source and report correspondence and the queue argument. |

They ran concurrently from 19:17:49 UTC. The receipt preserves request,
report and response digests and provider-specific token counters.
Claude reported an estimated list cost of $18.61. No Carbon cost was
available. These figures do not establish an actual charge.

## Findings

**Fable U1 changed the recommendation.** The lead and an independent
reviewer examined the installed GNAT primitive and both [original linked
products](original-runtime.json). The task lock prevents a lost signal,
but the primitive explicitly permits a wake without completion. A queued
worker resuming its loop could resubmit a still-pending call. This was
sufficient to withdraw the initial readiness recommendation and file
#584. The [new selection](profile-review.md) preserves the language and
the flow check while providing a completion loop. The [runtime review](runtime-review.md)
covers its service order and the separate environment wait.

**Controls added.** Fable suggested more body, local and paired-file
tests. The [guard probes](probe-receipt.json) covered direct and negated
tests of the guard and a shadowing local. The [six pairs](ali-receipt.json)
changed both copies of the same ALI record, including worker and unit
kinds. These probes used the earlier compiler. The
[regression change](https://github.com/berkeleynerd/silver/commit/9ac6baf9364520395f3c7a0646afce8d0b0c6ac2)
also checks the selected configuration and Linux binder. The archived
getter fixture tests configuration comparisons using historical reports.
Fresh runtime evidence comes from the [four production cases](controls.json).

**Carbon qualifications.** Protected operations can have initialized
scalar locals. The guard is resolved before any such shadowing.
The observed worker rules are `VC_CEILING_PRIORITY_PROTOCOL` and
`VC_TASK_TERMINATION`. Only `StaticTaskProjection.lean` changed between the
earlier native and Lean revisions. The [original inventory](../delivery/native-full-inventory.json)
lists 85 unit reports plus the text summary and SARIF, 87 files in all.
Use that [session comparison](../delivery/session-comparison.json) for
regeneration and the [regression receipt](../delivery/regression-final.json)
for binary hashes. The review's session counts, report descriptions and
binary prefixes were unreliable.

**Scope retained.** Carbon suggested including the converse caller
result directly in the delivery theorem and deriving identifier
distinctness from the lexical rules. Fable suggested deriving the ALI
layout from acceptance. The [caller result](../../../../proof/Silver/StaticTaskProjection.lean)
already states its observation and layout hypotheses. The [delivery
boundary](../../../assurance.md#static-tasks-and-persistent-loops)
distinguishes normalized evidence from raw file checks. These suggestions
would strengthen or repackage the existing theorems. Neither review
identified a violating input or a new claim that depends on them.
The separate [#542](https://github.com/berkeleynerd/silver/issues/542)
limitations remain explicit.

## Repair work and review scope

The settings below are selections. Effective model and effort were not
independently reported for these assignments. Elapsed times are approximate
where available. Internal token and cost totals were unavailable at this
checkpoint. Native tool durations are recorded separately in the receipts.

| Work | Selection | Scope and outcome | Elapsed |
| --- | --- | --- | ---: |
| Verify the original wait | GPT‑6.3 Astra Max | Confirmed the primitive permits early return and the worker has no recheck. | unavailable |
| [Profile review](profile-review.md) | GPT‑6.3 Astra Max | Checked D.13, SPARK, the selected code generator and the prototype. | 6 min |
| [Runtime review](runtime-review.md) | GPT‑6.3 Astra Max | Checked the prototype, bounded queue, first call record, service order and environment condition. | 408 s |
| Regression implementation | GPT‑6.2 Sol Extra High | Added configuration, guard, binder and paired ALI controls at `9ac6baf936`. | unavailable |
| [Implementation review](implementation-review.md) | GPT‑6.3 Astra Max | Checked `9ac6baf936`, four linked products and the early-return control. Qualified the attribution of the selection. The comment at `71762c795d` addresses this. | 270 s |
| Documentation inventory | GPT‑6.2 Sol Extra High | Located current configuration, ABI and Rosetta descriptions at `71762c795d`. | 205 s |
| Test dependency inventory | GPT‑6.2 Sol Extra High | Reconciled 1,104 methods and 626 supplemental inputs, then checked Rosetta consumers. | 4 min |
| Lead integration | Live settings unavailable | Reproduced the selection, changed the driver and its correspondence, verified controls and reconciled the test scope. | shared session |

The [independent closing review](closing-review.md) covers the assembled
repair and the validation inputs at [`48cf406cc9`](https://github.com/berkeleynerd/silver/tree/48cf406cc95a682da96736171ec77c7608c27d23).
It accepted the delivery on the qualified Linux x86-64 runtime.
The [cache review](cache-review.md) records its own scope and timing.
