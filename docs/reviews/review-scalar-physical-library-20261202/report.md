# Review: physical scalar-reader source/contract connection (Silver #444/#470, `7baa9fd2ad`)

Read-only review (Read, Glob, Grep). Nothing was built, proved or run; every statement comes from reading statements and bindings, and inferences are marked. Lean paths are under `proof/Silver/`; `adb:` means `src/silver_output_profile.adb`.

## Answer

The connection is a genuine derivation. I found no desired-result premise, no renamed equivalence and no omitted recursive callee, and every call site passes the same workers their actual arguments.

However, the two premise structures cannot both hold as stated. Two return clauses assert Ada result-subtype facts for argument values outside the Ada argument types, and the checked bodies copy those values into the result. Until two domain predicates are tightened, `PhysicalSource.library` and `PhysicalLibrary` deliver their conclusions vacuously. The repair is two conjuncts and two leaf lemmas, not an execution model.

## Findings

### F1 — High — Body equations contradict typed-result contracts outside the Ada argument types

Status: derived by reading; I did not compile a derivation of `False`.

`Typed` interprets the result subtype, not a postcondition (`ScalarOutputReaderContractMeaning.lean:54-56`). It holds for the Ada function only when the arguments have their Ada types. Two argument components are left at unconstrained Lean types.

**F1a: flow cells on no-user-calls frames**
- **Domain:** `FrameDomain` constrains `f.facts` only when `role ≠ .noUserCalls` (`ScalarCallConditionNativeIntegerContracts.lean:48-57`). `ActiveFlow.values` is an unconstrained `List Integer.Interval` (`PredicateFlowStorage.lean:13-15`).
- **Equation:** `Execution.integer` (`ScalarCallPhysicalSource.lean:93`) gives `IntegerBodies.atom` (`ScalarCallPhysicalSourceInteger.lean:52-55`) on every such frame. The scalar branch returns `normalize (bindingAt f.names f.facts …).bounds` (`ScalarOutputAtomSource.lean:90-93`, `ScalarFlowReader.lean:17-21`). `normalize` only canonicalises empty intervals (`IntegerIntervals.lean:57`).
- **Contract:** `NativeContracts.integer` (`ScalarCallPhysicalSource.lean:107`) gives `VerifiedOn` on the same frames (`ScalarOutputReaderContractMeaning.lean:113-114`). `Verified.position .atom` asserts `out.Typed` (`:57-60`), hence `bounds.Bounded` (`ScalarPrecedenceResults.lean:15-16`).
- **Witness:** text `x`, one binding spanning `[1,2)`, default catalogue, zero masks, empty array table, `declarationCount = 0`, `f.facts.values = [⟨0, 2147483648⟩]`. The atom at `p = 1` has an out-of-range bound that the contract says is in range.
- **Ada:** no conflict. The `Read_Atom` postcondition says nothing about `Bounds` (`adb:1321-1324`); the body reads `Facts.Values`, typed `Scalars.Interval` (`adb:1362`).
- **Affected:** `PhysicalSource.library` (`ScalarCallPhysicalSource.lean:157-158`) and the draft `actualLibrary`. `PhysicalLibrary` is not reached by this instance, because its Integer clauses require `ValidFlow`.

**F1b: package metadata in the catalogue, all roles**
- **Domain:** `Workers.Inputs.valid` (`ScalarCallConditionNativeWorkers.lean:83-88`) and `FrameDomain` constrain `catalog.library` only by `completed ≤ routines.length`. The existing `Metadata.Typed` (`PackageBindings.lean:270-278`) is not required.
- **Equation:** `Execution.user` (`ScalarCallPhysicalSource.lean:94-98`) and `BodyEquations.user` (`ScalarCallPhysicalLibrary.lean:53-55`). A package call returns the routine's `resultBounds` verbatim (`ScalarOutputCallEffects.lean:118-124`, `ScalarCallSourceFormals.lean:13-17`); the only guard is non-emptiness.
- **Contract:** `NativeContracts.user` asserts `v.Typed` (`ScalarCallPhysicalSource.lean:109-111`); `ReturnContracts.userType` asserts `ResultType` (`ScalarCallPhysicalLibrary.lean:76-77`).
- **Witness:** any valid configuration with a successful package-function call, with that routine's `resultBounds` replaced by a nonempty out-of-range interval. Inference: I did not expand `routineLookupModel`; resolution is by name (`ScalarCallFunctionHeadNative.lean:54-85`).
- **Affected:** this pair is inside `PhysicalLibrary` (`ScalarCallPhysicalLibrary.lean:86-88`), so that structure and `PackedReaders` are uninhabited as stated. `packed_catalogue_operands`, `packed_catalogue_input` and `PackedReaders.admitted` (`ScalarInitializerPackedContext.lean:49-92`) hold vacuously.

This is an over-wide Lean domain, not a semantic-answer assumption or a misreading of the Ada. It departs from `docs/trusted-boundary.md:1564-1569`, which keeps equations inside native domains including machine types.

**Repair:**
1. Add to `FrameDomain`, unconditionally: `f.facts.count ≤ maxBindings ∧ f.facts.model.scalars.Bounded`. This is the form already used at `PredicateNativeScalarHelpers.lean:516-519`. `frame_domain` gets it from `ValidFlow`; `default_frame_contracts` from the empty flow.
2. Add `catalog.library.Typed` to `Workers.Inputs.valid` and `FrameDomain`. Other consumers already carry it (`ScalarProcedureCallNativeArguments.lean:27`, `ScalarInitializerMainStatementEntry.lean:31`).
3. Pin both by proof: `UserCall.returned` is `Typed` under the repaired validity, and the scalar branch of `AtomSource.Value.eval` is `Typed` on the repaired `FrameDomain`.

### F2 — Medium — The new provider has no inhabitant, and the per-context `ToolContract` model does not supply one

- **What changed:** `model_tool_contract` quantifies over `context` (`ScalarInitializerPackedToolAssurance.lean:17`). A context `r.context …` exists only if `PackedReaders` is inhabited. The previous library had a constructed inhabitant, `Library.canonical` (`ScalarInitializerStaticBooleanReaders.lean:201-203`); the new path substitutes `r.physical` and constructs no `r`.
- **Is an unconditional joint provider required?** No. After F1, each clause is a checked-body denotation or a GNATprove-verified postcondition on the Ada domain. A Lean inhabitant for the user-call roles would re-prove GNATprove.
- **Why it is still a concrete gap:** the missing witness let F1 through. The "jointly inhabited" wording at `docs/assurance.md:1324-1326` and `docs/trusted-boundary.md:1539-1540` must not be extended to this endpoint.
- **Minimal missing witness (recommended, not blocking):** generalise `defaultPrimaryDomain` (`ScalarInitializerFlatDomains.lean:148-149`) from `TableFrame` to no-user-call `FrameDomain` frames. With `canonical_bodies`, `canonical_returns` and `canonical_refines` (`ScalarInitializerFlatWitness.lean:43-92`), that inhabits the Integer triple for the role `PackedReaders.defaults` uses. It fails today on F1a.

### F3 — Low — Three clauses are not gated by the routine they interpret

- **`NativeContracts.primitive`** (`ScalarCallPhysicalSource.lean:120`) has no token antecedent and is not a forward contract. It is the meaning of the scalar-helper primitives (`PredicateNativeScalarHelpers.lean:489-503`), derived elsewhere by `scalar_primitives` (`PredicateNativeLibraries.lean:92-119`). It is inhabited and independent of the source program. Derive it or move it under `Execution`.
- **`StringExecution.step`** (`ScalarCallPhysicalSource.lean:80-84`) inlines `Literal_At` through `ValueAtom.read`. Its antecedent omits `LiteralSource.Checked`, which is in scope at `bodyEquations`. Add the antecedent.
- **`Execution.user`** denotes the `Read_Many_Inputs` counted loop directly. The verified Static equality to `Input_Tail_Model` (`adb:7344-7346`) gates only `NativeContracts.user`. `modelTail_loop` (`ScalarCallInputTailSource.lean:60-70`) proves the two agree, so this is classification only against `docs/trusted-boundary.md:1504-1506`. Inference: inherited from the earlier user-call bridge.

### F4 — Info — `file` and its floor are vestigial in the two source equations

`Execution.user` and `ConditionExecution.relation` quantify `file`, but their right-hand sides use only `file.prefixBytes` (`ScalarCallReachedInputs.lean:10-13`, `ScalarCallOriginalReading.lean:159`). `.single a.text` has floor 1, so the user equation is assumed at every `p ≥ 1`. This creates no inconsistency. The packed floor is enforced only by the `started` hypotheses of the library theorems.

### No finding

- **`Selected`** applies to the single declared tree; no alternative renderings are quantified.
- **Facade selection:** every field is an existing checked record over `Source.outputBodyTokens`. The draft itself is unvalidated.
- **Unsound constructs:** no `axiom`, `sorry`, `Classical.choose` or `native_decide` in the physical family.

## What is established

- **Same tokens.** `Sources`, `Execution` and `NativeContracts` share one `tokens`. Each clause is an implication from that routine's own unique declaration (`SourceDeclarations.lean:48-123`) to a statement about the worker field of that name.
- **Domains.** Integer clauses cover both signs, all read modes, cursors 0 to length+1, rejected values, Bounded interval cells and default frames. Condition and tail clauses cover their full Ada preconditions. String clauses cover the whole state domain, but only for the `Read_String_In_Flow` argument tuple. The only over-wide points are F1.
- **Shared workers and arguments.** I compared `callFrame`, `integerAt`, `userAt`, `inputCalls` and `relationCalls` (`ScalarCallPhysicalLibrary.lean:20-44`) against the Ada sites:

  | Site | Ada lines |
  |---|---|
  | `Read_Scalar_In_Flow` body | `adb:4631-4634` |
  | `Relation_Model` operands | `adb:5471-5513` |
  | `Read_String_In_Flow` body | `adb:4694-4700` |
  | `Indexed_At`, `Image_At` Integer reads | `adb:2024-2050`, `adb:2336-2340` |
  | `Read_Atom` user call | `adb:1369-1370` |
  | Subscripts with `No_Elements` | `adb:1288-1293`, `adb:5131-5134` |

- **Induction.** `physical_readers_from_relations` (`ScalarCallPhysicalReaders.lean:36-71`) is a strong induction. `RelationsFromIntegers` is derived in `RelationBodies.from_integers`. `InvocationFacts` never mentions the workers.
- **Records.** Integer equality is on the full `FullResult`, and `readers` returns the full condition result. Nominal arrays go through `nominalMasked` and `arrayActualAfter`.

## What `actualSources` and `library` mean

- `actualSources` would establish that all 17 check records hold on the one complete token stream. It says nothing about any function.
- `library s exec native` only projects `exec` and `native` onto the application domain. All content is in the parameters.

## What remains a documented assumption

- **`Execution`:** restricted-Ada interpretation. Each checked body equals its tree evaluation, with shared callees as worker fields and non-recursive helpers as Lean reference functions. That second part is coarser than the older per-library bridges and should be stated in the docs.
- **`NativeContracts`:** the verified forward contracts and result subtypes — progress, typed results, read validity, and Static equalities between executables and ghost models.
- **Binding:** the link between a worker field and the routine of that name is carried by these hypotheses.

## Consumer requirements

1. Instantiate both shells from one `library` value, and derive `PackedReaders.defaults` from the same `exec` and `native` via `default_frame_contracts`. No in-tree theorem does this yet.
2. Supply `InvocationFacts`: `Tables` plus `storage`, with `s.cells` the actual `Initials` argument. `packedSite` makes this `rfl`; the single-file shell must match.
3. Show `file.first ≤ p` at every reached call. Cursor 0 and pre-floor cursors are outside the library theorems.
4. Show `count = f.count` at every condition call (`ScalarCallConditionNativeWorkers.lean:110-111`).
5. Supply `SameDeclarations` for the catalogue variants.
6. Use `w.strings a f` only for `Read_String_In_Flow`. Direct `Expression_At` calls with other tuples (`adb:4197-4229`) need their own family.
7. After F1, supply `catalog.library.Typed` at each site.
8. Keep `Execution` and `NativeContracts` as explicit hypotheses in the final theorems.

## Limits

- F1 is not machine-confirmed.
- I compared preconditions and call arguments, not token strings against Ada text.
- Not expanded: `IntegerNative.reached_call`, `flat_expression`, `noncall_projection`, `ReachedContext`, `routineLookupModel`, `CharacterAtom.read`.
- The `Valid_Context` / `Valid_Flow` comparison between Ada and Lean was partial.
- The audit for Ada types missing from Lean domains covered flow, cells, names, arrays, local functions, subtypes, library, masks and watch. Other components are by inference.
- The Main consumers and the draft's elaboration were not reviewed.
