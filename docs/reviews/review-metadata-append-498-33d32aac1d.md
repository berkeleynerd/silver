# Independent review of #498 at `33d32aac1d`

**I accept the source correspondence and domain argument on static review.** The candidate repairs both stale headers and connects the selected ghost contract to the procedure metadata that the successful native caller returns. I found no additional defect. Focused Lean acceptance and complete delivery assurance remain pending. [Finding #498](https://github.com/berkeleynerd/silver/issues/498)

I reviewed `33d32aac1dbbe232f9733c94d6faf01175164a9a` against `6ea8b39ff146dc83f5e6295e02cf34ed9cfb81e8` on Linux x86-64. The three changed files under `proof/Silver/` have these SHA-256 values.

| File | SHA-256 |
| --- | --- |
| ProcedureDeclarationHighSource.lean | `61fbc00c96b228d0ca87c2d4da22c34fdf8a60b4b29de1e803ace1224e19db11` |
| ProcedureDeclarationHighSourceParts/Body.lean | `7ddd8ae0c9c833dfeed9dc9ec7c7533001670a9972b55118d34b9ac9f2790da7` |
| ProcedureDeclarationHighSourceParts/MetadataAppendExpectedTokens.lean | `0d36c9a5ad9f64b339be088e817212dc10dc72e01c6f7335f671cbda945ce6eb` |

## Source selection

I independently extracted the full `Lemma_Procedure_Metadata_Append` header at `src/silver_output_profile.adb:9156` and the `Procedure_Body_At` forward declaration at line 9291 from immutable Git objects. The original `b021da8761` expectations contained 138 and 150 tokens. The repaired expectations match all 141 and 143 native tokens, respectively. The native file on all three snapshots hashes to `1d937ec24517f79819e9b51f429d9d1edb07caeb8abc04bcb7ade658fcd52e8d`.

I compared the ghost header text, both decoded character lists and both literal token lists in the compact witness and complete-source selector. I also read the typed procedure body's `signature ++ aspects` directly and matched it to the forward declaration. `ProcedureDeclarationHighSourceCandidate.checked` joins the actual body, both declaration forms and the ghost header. `ProcedureDeclarationHighSourceChecks.checked_source` transfers that candidate to the actual output-profile tokens consumed by `ComposeSourceBridge.procedureDeclarations`. Main's bounded preflight records 34 matching selections across 16 helper names, SHA-256 `66a3a5aa363748e3c00f07d03fadf3c32310e576f08c807586a2ff44a4b75163`. My independent extraction covers the two repaired headers.

## Meaning of the ghost contract

`CurrentChecked.metadata_append_contract` at `ProcedureDeclarationHighSource.lean:65` handles any signature. A positive name start eliminates the absent `(0, 0)` case of `Names.ValidNameState` and yields the exact native name span. The zero-count branch requires formal-first zero even when the environment already contains other procedures' parameters. For a positive count it permits any bounded window, including a proper subwindow. Neither branch constrains the signature's effect summary. The original text and table bounds apply on every native call. The list-based append argument itself works on a broader text domain.

`ProcedureBindings.ValidSignature` at line 95 of `ProcedureBindings.lean` has precisely those two window cases. Native `Valid_Metadata` at `src/silver_procedure_bindings.ads:65` tests the same fields of each live signature. `append_valid` in `ProcedureMetadataValidity.lean:49` preserves existing rows and parameter bounds and checks the new signature within the procedure capacity. Both the native append at spec line 107 and its Lean operation copy the complete signature. Arbitrary effect data survive the append even though validity does not inspect them.

## Meaning at the physical call

`CurrentChecked.procedure_body_metadata` at `ProcedureDeclarationHighSource.lean:84` derives the window from `BodyDomain`. With first-formal zero the caller computes a zero count. Otherwise the first formal lies in the parameter pool and the computed count is exactly the remaining suffix length, including the final parameter. The calculation uses the native lower/upper bounds and preserves the zero-formal case for a nonempty pool. The nonzero returned cursor establishes that execution reached the helper. Locals, input binding, prefix and closing rejections all return before the native ghost call. The standalone helper theorem covers its full declared domain regardless of caller reachability.

Native lines 9345–9350 pass the same signature to the ghost helper and to the actual append. `ProcedureBodyNative.Frame.ending` chooses the full scan from the reached body reader, and `Ending.install` appends to `input.frame.procedures` using `ending.result.completedEffects`. The physical theorem establishes equality to that complete appended metadata and its validity. The direct and called-operation masks, validity query and invalid-input path flags are computed by `Completed_Effects` at native line 4420. No new callback agreement, positive-count assumption, default effect or postulated append result enters either theorem.

The 16 prior caller drafts still match the recorded `b021da8761` hashes. The next focused evidence is `Silver.ProcedureDeclarationHighSourceChecks` on the three files above, followed by the applicable integrated source/module/axiom checks under #480. The native code has no delta for this finding. This reviewer authored no implementation and launched no validation. The selected review setting was GPT-6.2 Astra at Max. Independent runtime model/effort, token and cost measurements were unavailable. Read-only review ran approximately 19:53–19:57 UTC on December 4, 2026.
