# Independent review of the flow contract memory repair

I found no source-level defect in the change to
`proof/Silver/ScalarOutputTextContracts.lean` on delivery branch
`feat/scalar-expressions-444`. I reviewed the working tree against
`03b03fb3bf`, with Git blob `738de13906a94f0e5c8232b1aeb6a73aac5bb876`
and file SHA-256
`900ab4ec635609d599abaa14cf9c9cfa2b51b3383b40e2fb07a77f7b1f7d7204`.
The single diff hunk changes the right-hand side of
`NativeText.Contracts.flowSpecification`.
[Reviewed definition](../../proof/Silver/ScalarOutputTextContracts.lean)

The delivery lead matched the reviewed blob to commit `be3d1156e1`. The reviewer was assigned GPT-6 Astra at Max effort. Independent runtime settings and token/cost telemetry were unavailable.

## Token correspondence

Joining the 13 new literal fragments with one ASCII space reproduced the
original 1,237 bytes exactly. The longest fragment is 121 bytes. All twelve
cuts fall on whitespace outside quoted literals and comments. Each fragment
contains supported ASCII, so evaluating each with the existing single-line
lexer preserves every identifier, attribute, operator and delimiter. The
independently tokenized fragments produced the same 251 suffix tokens in
order. The unchanged `ValueAtom.flowHeader` supplies the first 41 tokens.
The SHA-256 of the complete 292 UTF-8 tokens joined by NUL is
`4744b18c0268f00df12973774fe5616d08d393204123ec53a6e15da7d8a8fc3d`.
This covers the masked-name precondition, static call arguments, complete
result-read postcondition and two-component termination variant.

I used a separate read-only Python scanner for the expected terms and the
actual Ada file. I checked unique outer-semicolon and `is` headers, ordinary
bodies through their own named end, and the integer word declaration.
The 13 reviewed parts concatenated to the same 118,698 tokens as the
authoritative Ada file. All seven selections were unique and matched exactly
on both that file and parts 4+5 (18,246 tokens). The results were 4 tokens
for the integer marker, 274/65/118 for the scalar declaration/header/body
and 292/41/105 for the string declaration/header/body. The same three
string extractions also matched on the independent 4,043-token contract
fragment.
[Ada source](../../src/silver_output_profile.adb)
[Reviewed tokens](../../proof/Silver/ReviewedOutputShape.lean)

## Proof and source bindings

The public definition type remains `List String`. The two `Checked`
structures and the public types and bodies of `checked_fragment`,
`part_checked` and `reviewed_checked` retain their original source bytes.
Both failing leaves still require kernel evaluation at the same goal on the
same complete input. The full-file bridge still compares all seven
extractor results, then uses
`Output.SourceBridge.actual_complete_shape.2.1` to bind the reviewed file
to `Source.outputBodyTokens`. The Ada source certificate checks
`Source.lex Source.outputProfileBody = some Source.outputBodyTokens`.
The direct text-contract source check also retains its unique full-file
extraction. The predicate and physical endpoints retain their original
source requirements. No extractor, pin, axiom, trusted boundary, resource
setting or native program changed in the reviewed diff.
[Fragment](../../proof/Silver/ScalarOutputTextContractsFragment.lean)
[Paired parts](../../proof/Silver/ScalarFlowWrapperSourceParts.lean)
[Complete-file transport](../../proof/Silver/ScalarFlowWrapperReviewedSource.lean)
[Physical endpoint](../../proof/Silver/ScalarCallPhysicalSourceChecks.lean)
[Predicate endpoint](../../proof/Silver/PredicateSourceChecks.lean)
[Source identity](../../proof/Silver/OutputSourceBridge.lean)

I performed no Lean, build, native proof or test run. The delivery lead owns
the focused kernel checks and final integrated assurance. This review covers
the exact blob above and makes no runtime or peak-memory measurement.
