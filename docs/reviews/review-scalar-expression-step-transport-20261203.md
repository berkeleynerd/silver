# Independent review of the Expression_Step proof transport

No source-level findings on the proposed one-private-proof patch against
delivery `c0ff8c4e49`. I reviewed the unapplied patch and reconstructed the
result in memory. The patch SHA-256 was
`dd77d810c3b002b5c6794394ba953b0e14071d020170c83c659bda42b0d9e632`.
The resulting `ComposeContractSourceCandidate.lean` SHA-256 was
`847603829093c7dd5bef921180809f1bb14e4f0cb9d21d8e5a48a92056174b32`.
[Reviewed patch](../evidence/scalar-expression-calls-444-20261130/expression-step-kernel-20261203/expression-step.patch.gz)

`refinement_fact_17` still requires the unique top-level semicolon header
for `expression_step` in the complete `Output.SourceShape.outputImplementation`
to equal `some NativeText.WorkerSource.stepSpecification`. The proposed
`Eq.trans` proves equality between the same full-file extractor and the
same name/terminator extractor on `stepFragment`, using `decide +kernel`.
The already imported `WorkerSource.step_declaration` then yields the original
RHS. Its proof checks the exact specification in the kernel.
The midpoint is fixed by the type of the existing theorem. A missing or
ambiguous full-file header cannot satisfy the complete conclusion.
[Unique selector](../../proof/Silver/SourceDeclarations.lean)
[Existing checked declaration](../../proof/Silver/ScalarOutputTextWorkerFragment.lean)

Using an independent read-only Python scanner, I compared the 918-token step
fragment, all 118,698 reviewed tokens and the authoritative Ada file. Each
contains exactly one 333-token semicolon header and one distinct 95-token
`is` header for this name. The complete reviewed stream equals the entire
actual Ada token stream. The forward header equals the modeled 94 formal
tokens, six return-type/global tokens, all 128 precondition tokens, and all
105 postcondition/variant tokens in order. Its UTF-8 NUL-joined SHA-256 is
`7c75fe087c516f7a3a55110fdd2d72a7242a610d5861518ccb11699c005d781e`.
[Modeled specification](../../proof/Silver/ScalarOutputTextWorkerContracts.lean)
[Authoritative source](../../src/silver_output_profile.adb)

The patch changes only the private proof body. All imports and theorem
types retain their original bytes. The protected candidate already imports
the fragment and gains no authoritative source import. The candidate
constructs `RefinementFor Output.SourceShape.outputImplementation` using
this field. `Compose.SourceBridge.actual_checked` rewrites the certified
complete body with `Output.SourceBridge.actual_complete_shape.2.1` and
consumes the candidate. Its `actual_refinement` projects
`RefinementFor Source.outputBodyTokens`. The original lexer certificate
still ties those tokens to the included Ada source. The authoritative
text-worker check uses this same transport pattern independently.
[Candidate refinement](../../proof/Silver/ComposeContractSourceCandidate.lean)
[Source facade](../../proof/Silver/ComposeSourceChecks.lean)
[Full-file correspondence](../../proof/Silver/OutputSourceBridge.lean)
[Parallel source obligation](../../proof/Silver/ScalarOutputTextSourceChecks.lean)

No kernel, build or test ran in the review lane. The delivery lead owns
verification against the reduced proof, including the focused source target
and the integrated audit.

## Review attribution

The delivery lead recorded the reviewer’s harness turn as `gpt-6.2-astra`
with `max` reasoning effort, the requested Astra Max review. It ran
14:07:49–14:10:17 UTC on December 3, 2026, for 148.724 seconds. The
harness usage increased by 1,042,481 input tokens, including 1,024,768
cached input tokens, and 4,356 output tokens, including 261 reasoning
tokens. The harness supplied no monetary charge. The original review’s
SHA-256 is `486d4ef5121ea1844d9292abe52a755dc1ebd948a01e65ad5858b8ede8954b81`.
The lead adjusted links for this repository location and added this
attribution. [Original review](../evidence/scalar-expression-calls-444-20261130/expression-step-kernel-20261203/independent-review-original.md.gz)
