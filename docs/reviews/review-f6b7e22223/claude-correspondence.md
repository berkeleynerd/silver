# PR #424 proof review — Ada-to-Lean source correspondence and complete contracts

Target `f6b7e22223154cb4b2c99a4d12f02b1862a630d8`, base `c13e1cd302`. Read-only inspection; nothing was run.

## 1. Scoped verdict

**No demonstrated soundness defect in the correspondence paths I traced.** One Medium candidate remains open: the endpoint's premise record `Actual.Imports` has no constructed inhabitant, so non-vacuity of the advertised theorems is not kernel-established. Coverage is partial; several source-binding families were located but not line-checked (listed below).

**Strongest confirmed claims (traced tokens → tree → equation → consumer):**

- **Certified bytes.** New bindings use `include_str` of the real `src/` files (`PackageBindingsBodySource.lean:8`), with Lake input dependencies (`lakefile.lean:60-94`). `packageBindingsBodyTokens_correct` (`PackageBindingsBodyCertificate.lean:2449-2459`) reduces to per-line kernel checks plus exact reconstruction.
- **Extraction is unique and fail-closed.** `functionHeader`, `ordinaryFunction`, `expressionBody` and `declaration` return `some` only for exactly one match over the whole stream (`SourceDeclarations.lean:48-51`, `ComposeBooleanDeclarationSource.lean:15-39`, `SourceLexer.lean:245-274`).
- **Candidate equality reaches the actual tokens.** Each `actual_checked` field proves `extract Source.outputBodyTokens = extract candidate` by `decide +kernel`, then transports. The conclusion is about the authoritative stream, not the candidate.
- **Tokens and meaning share one tree constant.** `ObjectNative.body` appears in both `ObjectSourceChecks.Checked.bodySource` and `object_meaning` (`ApplicationPackageDeclarationsObjectMeaning.lean:155`). The same holds for `analyzeBody`, the Names bodies, `ApplicationPackageSpelling.body` and the static-Boolean bodies. `BooleanInitializerNative.body` is shared too, but only for its context and position sub-expressions; its statement skeleton is literal tokens (finding C2).
- **Renderer and evaluator rigor.** Precedence classes reject non-left-associated `+`/`-`, mixed `and then`/`or else`, and `not` over non-primaries (`ApplicationNativeGuards.lean:132-143`). Implicit initialization follows native component defaults (`ApplicationNativeInitialization.lean:54-73`), which matters for `Result.Boolean_Value` on the `Local` path of `Package_Object_At`.
- **Silver_Names (#426) end to end.** `stepBody`, `operationBody` and `packageBody` match `src/silver_names.adb:61-141, 205-224` by my line comparison. The assumed lexical contracts match `silver_output_lexical.ads:268-274, 369-376, 392-399`, and `Names.model_interpreted` supplies a consistency witness.

**Unexamined joins (located, not line-checked):**

- Signature and Specification trees against native source.
- Completion and Unit trees beyond their headers.
- `Package_Call_At`, `Package_Callee`, `Routine_Frame`, `Imported_Frame`, `Hide_Outer`, `Visible_State`, `State_Target`, `State_Reads`, `Imported_Package`, `Charge_Unit`.
- All of `silver_package_bindings.*` and the `silver_scalar_expressions.*` diff (`Read_Reference`).
- Inherited Compose/Predicate trees and pins touched by the 2,029-line profile diff.
- The parenthesization repairs in the Function/Procedure bindings.
- Report-metadata units and `silver.adb`.

## 2. Claim map

| Claim | Lean / native anchor | Status |
| --- | --- | --- |
| Actual bytes lexed | `*Source.lean` `include_str`; `*_correct` | Derived (kernel); Lake/cache trusted |
| Helper bodies and headers equal reviewed trees | `ApplicationPackageSourceActual.CheckedSource` (`:41-80`) | Derived |
| A helper's meaning is its tree's evaluation | `Names.InterpretedSource`, `ApplicationUnits.InterpretedSource`, `Recursive.Equations` | **Assumed** — the documented frontend-interpretation premise |
| Loop and contract meanings | `read`, `take`, `identifierMatch`, `ReaderContracts`, `AppendContract.result` | **Assumed** — pinned contract, hand-read; GNATprove trusted for body ⊨ contract |
| Recursive readers with model leaves | `Equations (nativeReaders r) NativeDomain` with `extend` totalization (`ApplicationPackageStatementImportsTail.lean:38-52`) | **Assumed**; equivalent to `RecursiveSource.Definitions`; relies on GNATprove call-site preconditions |
| Tree evaluation equals model on native domain | `interpreted_*`, `object_meaning`, `signature_exec_iff`, `main_meaning`, `Library.determined` | Derived |
| Native acceptance implies assurance | `Imports.accepted_assurance` (`ApplicationPackageOriginalSourceAssurance.lean:56`) | Derived, **conditional on `Imports`** |
| `Imports` is satisfiable | — | **Not established** (C1) |

Domain alignment I checked directly:

- `ValidNameState` and `ValidContext` against the Names preconditions.
- `SourceChecks.Domain` and `ResultContract` against the four `Static_Boolean_*` contracts (`src/silver_output_profile.adb:8032-8106`).
- `ReaderFrame` against `Valid_State`.
- `Fits` guarded subtraction (`guarded_lengths`).
- Natural-subtraction guards at `:8443-8445`, `:8825-8827` and `:9491`: short-circuiting makes the `Nat` truncation in `Expr.sub` (`ApplicationNativeCore.lean:1346`) unobservable there. Other `.sub` uses were not enumerated.

## 3. Candidate findings

**C1 — Medium, unresolved candidate: no joint-inhabitation witness for the endpoint premise record.**

- **Where.** `Silver.ApplicationPackageOriginal.Actual.Imports` (`ApplicationPackageOriginalSourceAssurance.lean:20-39`), with components `ApplicationPackageCompletion.Library` (`ApplicationPackageCompletionLibraries.lean:46-53`), `ApplicationPackageMain.BodyLibraries` (`ApplicationPackageMainBodyComposition.lean:15-19`), and the identities `packageInterpreted` / `mainInterpreted`.
- **Missing join.** Searches of `proof/` find no term of `Imports`, `Library`, `BodyLibraries`, `Recursive.Equations … NativeDomain` or `RecursiveSource.Definitions`.
- **What does exist.** Leaf witnesses only: `ApplicationUnits.model_interpreted`, `PackageBindings.model_primitives` / `model_equations`, `Names.model_interpreted`, `BooleanInitializer.modelLibrary`, `closed_body_reads`, `signature_exec`, `model_tool_contract`.
- **Why it matters.** Both endpoint theorems quantify over `Imports`. The record contains termination claims (`∃ fuel`) and hand-transcribed contracts, so a single over-strong field would make the conclusions vacuous without any build failure. Earlier increments documented concrete models that "inhabit the equation and native range/progress interfaces" (`docs/assurance.md` §Mechanical proofs); the package account claims this only for the tool contract.
- **What I did not find.** No inconsistency. The fields I read are individually plausible.
- **Smallest repair.** Construct a closed model `Imports` from the existing leaf models plus `closedReader`, `readSignature` and well-founded model readers for Basic/Statement/Tail; or at least prove `Nonempty` for `Recursive.Equations (sourceReaders modelReaders) NativeDomain`. Failing that, state the limitation in `docs/assurance.md`.

**C2 — Low: some new-path meanings are pin plus hand reading, not typed rendering.**

- `Append_Package_Formal`'s body has no typed tree. `AppendChecked` pins the header only, and `AppendContract.result` (`ApplicationPackageDeclarationsAppendContract.lean:31-40`) is a manual reading of the postcondition at `src/silver_output_profile.adb:8344-8376`. My own reading of the three branches agrees with it.
- `BooleanInitializer.render` / `execute` (`ApplicationPackageBooleanInitializer.lean:15-24`) fix the two-statement skeleton as literal tokens and associate the `Read_Condition_Into` actuals by hand.
- Current impact: none found. Repair: render the skeleton as a typed command, or enumerate both items as contract-interpretation premises.

**Docs-only qualification.** `docs/trusted-boundary.md` §"Source correspondence and semantic assumptions" has no package paragraph. It should name the three premise kinds inside `Imports` (body equations, interpreted contracts, totalized recursive leaves) and the status of C1.

**Optional.** A structural-control lemma that `TopHeadersAt` / `CallableHeadersAt` are functional would make the #428 `Classical.choose` inventory (`PredicateScalarHeaderInventory.lean:115-118`) self-evidently complete.

## 4. Prior repairs and questions

- **#426 — confirmed.** `Package_Hides` is in `operationBody`, and `interpreted_operation` covers the full context/span domain. All native consumers forward the frame's context and package span (`src/silver_output_profile.adb:687-693, 2725-2727, 3790-3792, 4218-4220, 6295-6320`); none relies on the defaults. The Lean trees for those inherited callers were not line-checked.
- **#427 — confirmed.** `nameAllowedBody` is bound to actual tokens. `checked_allowed_meaning` holds for every text and span. The native list has 28 names, matching the catalogue, and the guard is used at `:8604`.
- **#428 — structure confirmed only.** `.other` requires `token ≠ .declarations`, so the relation is syntax-directed. Leaf tightness was not examined.
- **#429 — confirmed.** `BooleanInitializer.actual_checked` and `ApplicationPackageSpelling.SourceChecks.actual_checked` are authoritative-token instances, present in `CheckedSource` (`ApplicationPackageSourceActual.lean:52, 60`). They are consumed through `ObjectLibraries.values.booleanInitializer` and `IdentityLibraries.spelling`, and `Silver.lean:53-56` roots the added modules. The spelling model handles arbitrary `Word'First`.
- **#430 / #431** — outside my dimension.
- **Grouping repairs** — not verified beyond the record.

Questions for the lead and other scopes:

1. Does the owner's standard require inhabitation of `Actual.Imports` (C1)?
2. Semantics: does any executable package-path code observe inactive array cells? `Field.set .scalarCount` models count writes as `take` (`ApplicationNativeCore.lean:900`), growth uses bespoke commands such as `.appendBoolean`, and I did not read their render/eval pairing.
3. Endpoint: `mainReaders` is constrained only by `mainInterpreted`. I believe this generality is harmless; please confirm `SourceMeaning` for Main does not weaken on it.
4. Semantics: are the #428 header relations tight?
5. Evidence: did the complete run `aab88f744c07` rebuild the `decide +kernel` actual-token checks against the final `src/` bytes?
6. Endpoint: the driver's `Pack` → `Analyze` → `Representable` join and the file lookup derived from `Imported_Package` are native-only.

## 5. Limitations

- No kernel, prover, build or test was run; no retained validation packet was opened. The counts (21,878 checks, 219,642 declarations, 817 IDs) are cited from the PR text and documents, not examined.
- Correspondence was line-checked for Silver_Names, `Package_Object_At`, `Same_Package_Spelling`, `Boolean_Initializer_After` and `Append_Package_Formal`'s contract. For Application_Units (`Fits` and the contracts), the static-Boolean family, Analyze, Main and the recursive readers I checked headers, domains and structure only.
- The remaining families in section 1 are inventory only. This is not an exhaustive audit of the 815 proof files.
- Model Fable 5.2 at CLI effort Max, as selected by the owner; I cannot observe the live effort setting. Runtime and usage are supplied by the launcher.
