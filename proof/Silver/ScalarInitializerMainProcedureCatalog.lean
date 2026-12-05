module

public import Silver.ScalarInitializerMainCatalog

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainCatalog
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainWalk

/-- Every executable prefix entry has the signature and exit effects of the
procedure installed at that physical ordinal. -/
structure ProcedureTable (state : ParserState) (earlier : ScalarProcedures.LocalTable) : Prop where
  signatures : earlier.signatures = ProcedureBindings.catalogSignatures state.procedures state.arrayNames.types
  summaries : earlier.entries.map ScalarProcedures.LocalEntry.summary =
    state.procedures.items.map fun item => ProcedureEffects.ofMetadata item.effects

theorem ProcedureTable.lookup {state earlier} (table : ProcedureTable state earlier) {id : Nat}
    (positive : 0 < id) (bound : id ≤ state.procedures.items.length) :
    let row := ProcedureBindings.signature state.procedures id
    ∃ entry, earlier.entry id = some entry ∧
      entry.signature = ProcedureBindings.signatureModel state.procedures row state.arrayNames.types ∧
      entry.summary = ProcedureEffects.ofMetadata row.effects := by
  have typed : (earlier.entry id).map ScalarProcedures.LocalEntry.signature =
      some (ProcedureBindings.signatureModel state.procedures
        (ProcedureBindings.signature state.procedures id) state.arrayNames.types) := by
    rw [ScalarProcedures.LocalTable.entry_signature, table.signatures]
    exact ProcedureBindings.catalogSignatures_lookup positive bound
  cases found : earlier.entry id with
  | none => rw [found] at typed; contradiction
  | some entry =>
    rw [found] at typed
    have nativeIndex : id - 1 < state.procedures.items.length := by omega
    have slot : earlier.entries[id - 1]? = some entry := by
      simpa only [ScalarProcedures.LocalTable.entry, Nat.ne_of_gt positive, ↓reduceIte] using found
    have summary := congrArg (fun xs : List ProcedureEffects.Summary => xs[id - 1]?) table.summaries
    simp only [List.getElem?_map, slot, List.getElem?_eq_getElem nativeIndex, Option.map_some] at summary
    refine ⟨entry, rfl, Option.some.inj typed, ?_⟩
    simpa only [ProcedureBindings.signature, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem nativeIndex, Option.getD_some] using Option.some.inj summary

theorem ProcedureTable.header {text state arguments earlier} (table : ProcedureTable state earlier)
    (valid : Expressions.ValidState text state) (ready : ProcedureHeaderReady text state arguments)
    (parameters : (procedureHeaderParameters text state arguments).position ≠ 0) :
    ProcedureTable (procedureHeaderFrame text state arguments) earlier := by
  have pool := procedureHeader_pool valid.procedures valid.2.2.2.2.2.2.2.1 valid.arrayTypes parameters
  refine ⟨table.signatures.trans ready.catalogPrefix.symm, ?_⟩
  change _ = (procedureHeaderParameters text state arguments).procedures.items.map _
  rw [pool.items]
  exact table.summaries

private theorem oldProcedures {text state next earlier} (table : ProcedureTable state earlier)
    (valid : Expressions.ValidState text state) (known : CallableTypesKnown state)
    (fields : NoncallableTypeExtension state next) : ProcedureTable next earlier := by
  obtain ⟨more, types⟩ := fields.typePrefix
  constructor
  · rw [fields.procedures, types, ProcedureBindings.catalogSignatures_typePrefix _ _ _ valid.procedures known.procedures]
    exact table.signatures
  · rw [fields.procedures]
    exact table.summaries

private theorem declaredProcedure {d : Ordinary.LocalProcedure} {state arguments functions earlier lengths after calls}
    (table : ProcedureTable state earlier)
    (parsed : Ordinary.ProcedureAt d state arguments functions earlier (procedureHeaderFrame d.file.prefixBytes state arguments) lengths after)
    (seen : Ordinary.ProcedureObservations calls d.file.prefixBytes state arguments d.locals.control d.bound d.ready after)
    (ok : (ProcedureBodyNative.declaration calls d.file.prefixBytes state arguments).position ≠ 0) :
    ProcedureTable (ProcedureBodyNative.declaration calls d.file.prefixBytes state arguments) (d.append functions earlier after) := by
  let text := d.file.prefixBytes
  let h := procedureHeaderFrame text state arguments
  let item := {procedureSourceEntry h (procedureNameFirst text state) (procedureNameAfter text state) with
    effects := after.completedEffects}
  have header := (ProcedureBodyNative.declaration_header parsed.outerValid ok).1
  have localFrame := parsed.headerRead.bodyRanges (readStoredObjects_source parsed.declarations)
  have samePool : d.locals.control.procedures = h.procedures := by rw [localFrame.fields]
  have sameFirst : d.locals.control.firstProcedureParameter = h.firstProcedureParameter := by rw [localFrame.fields]
  have sameTypes : d.locals.control.arrayNames.types = h.arrayNames.types := by rw [localFrame.fields]
  have previous : ProcedureTable h earlier :=
    table.header parsed.outerValid header (ProcedureBodyNative.declaration_stages ok).2.1
  have formals : procedureFormals d.locals.control = procedureFormals h := by
    simp only [procedureFormals, procedureFormalStart, samePool, sameFirst, sameTypes]
  have sig : d.signature = ProcedureBindings.signatureModel h.procedures item h.arrayNames.types := by
    change (⟨procedureFormals d.locals.control⟩ : ScalarProcedures.Signature) = _
    rw [formals]
    apply congrArg ScalarProcedures.Signature.mk
    change ProcedureBindings.formalModels h.procedures (procedureFormalStart h)
      (h.procedures.parameters.length + 1 - procedureFormalStart h) h.arrayNames.types =
        ProcedureBindings.formalModels h.procedures h.firstProcedureParameter (procedureFormalCount h) h.arrayNames.types
    rw [procedureFormalStart_count h header.bound]
    by_cases bare : h.firstProcedureParameter = 0
    · simp only [procedureFormalCount, bare, ↓reduceIte, ProcedureBindings.formalModels]
    · simp only [procedureFormalStart, ite_eq_right bare]
  obtain ⟨_, _, _, _, _, _, _, _, installed⟩ := seen.successfulEnding ok
  rw [installed]
  constructor
  · change (earlier.append (d.entry functions earlier after)).signatures =
      ProcedureBindings.catalogSignatures (ProcedureBindings.append h.procedures item) state.arrayNames.types
    rw [ScalarProcedures.LocalTable.append_signatures, ProcedureBindings.catalogSignatures_append, ← header.arrayTypes]
    calc
      _ = ProcedureBindings.catalogSignatures h.procedures h.arrayNames.types ++ [d.signature] :=
        congrArg (fun xs => xs ++ [d.signature]) previous.signatures
      _ = _ := congrArg (fun s => ProcedureBindings.catalogSignatures h.procedures h.arrayNames.types ++ [s]) sig
  · change (earlier.entries ++ [d.entry functions earlier after]).map ScalarProcedures.LocalEntry.summary =
      (h.procedures.items ++ [item]).map (fun item => ProcedureEffects.ofMetadata item.effects)
    simp only [List.map_append, List.map_cons, List.map_nil, previous.summaries]
    rfl

/-- Array type declarations can extend the table without changing the nominal
identity of an earlier formal. A procedure declaration appends exactly its
source-order signature; the other alternatives preserve every earlier slot. -/
theorem procedureStep {p : MainWalk.Program} {s next row checks} (source : Step p s next row checks)
    (valid : Expressions.ValidState p.file.prefixBytes s.parser) (known : CallableTypesKnown s.parser)
    (table : ProcedureTable s.parser s.procedures) : ProcedureTable next.parser next.procedures := by
  cases source with
  | object r _ => exact oldProcedures table valid known (objectFields p.file s.parser _ r.val)
  | typeDecl selected => exact oldProcedures table valid known (typeFields (MainDispatch.choose_source selected))
  | @ordinary next d lengths after unit selected original observed =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    rw [← unit] at ok ⊢
    have installed := (observed.installed original ok).2.2.2.2.2.2.2.2
    rw [installed]
    exact ⟨table.signatures, table.summaries⟩
  | @procedure next d lengths after unit selected original observed =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    rw [← unit] at ok ⊢
    exact declaredProcedure table original observed ok
  | @expression body next original selected =>
    obtain ⟨rfl, _⟩ := MainDispatch.choose_source selected
    rw [original.installed]
    exact ⟨table.signatures, table.summaries⟩

end Silver.ScalarFunctions.Initializers.MainCatalog
