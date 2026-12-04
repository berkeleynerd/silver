module

public import Silver.ScalarInitializerMainCatalog

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainCatalog
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainWalk

/-- The executable procedure prefix uses exactly the native signatures and
pooled nominal array types visible at this declaration. -/
def ProcedureTable (state : ParserState) (earlier : ScalarProcedures.Environment) : Prop :=
  earlier.signatures = ProcedureBindings.catalogSignatures state.procedures state.arrayNames.types

theorem ProcedureTable.lookup {state earlier} (table : ProcedureTable state earlier) {id : Nat}
    (positive : 0 < id) (bound : id ≤ state.procedures.items.length) :
    ScalarProcedures.lookup earlier.signatures id = some (ProcedureBindings.signatureModel state.procedures
      (ProcedureBindings.signature state.procedures id) state.arrayNames.types) :=
  table ▸ ProcedureBindings.catalogSignatures_lookup positive bound

private theorem oldProcedures {text state next earlier} (table : ProcedureTable state earlier)
    (valid : Expressions.ValidState text state) (known : CallableTypesKnown state)
    (fields : NoncallableTypeExtension state next) : ProcedureTable next earlier := by
  obtain ⟨more, types⟩ := fields.typePrefix
  unfold ProcedureTable
  rw [fields.procedures, types, ProcedureBindings.catalogSignatures_typePrefix _ _ _ valid.procedures known.procedures]
  exact table

private theorem declaredProcedure {d : Ordinary.LocalProcedure} {state arguments functions earlier lengths after calls}
    (table : ProcedureTable state earlier)
    (parsed : Ordinary.ProcedureAt d state arguments functions earlier (procedureHeaderFrame d.file.prefixBytes state arguments) lengths after)
    (seen : Ordinary.ProcedureObservations calls d.file.prefixBytes state arguments d.locals.control d.bound d.ready after.scan)
    (ok : (ProcedureBodyNative.declaration calls d.file.prefixBytes state arguments).position ≠ 0) :
    ProcedureTable (ProcedureBodyNative.declaration calls d.file.prefixBytes state arguments) (d.append functions earlier) := by
  let text := d.file.prefixBytes
  let h := procedureHeaderFrame text state arguments
  let item := procedureSourceEntry h (procedureNameFirst text state) (procedureNameAfter text state)
  have header := (ProcedureBodyNative.declaration_header parsed.outerValid ok).1
  have localFrame := parsed.headerRead.bodyRanges (readStoredObjects_source parsed.declarations)
  have samePool : d.locals.control.procedures = h.procedures := by rw [localFrame.fields]
  have sameFirst : d.locals.control.firstProcedureParameter = h.firstProcedureParameter := by rw [localFrame.fields]
  have sameTypes : d.locals.control.arrayNames.types = h.arrayNames.types := by rw [localFrame.fields]
  have inside : h.firstProcedureParameter ≤ h.procedures.parameters.length := header.signature.2.2.2.1
  have count : h.procedures.parameters.length + 1 - h.firstProcedureParameter =
      h.procedures.parameters.length - h.firstProcedureParameter + 1 := by omega
  have sig : d.signature = ProcedureBindings.signatureModel h.procedures item h.arrayNames.types := by
    change (⟨procedureFormals d.locals.control⟩ : ScalarProcedures.Signature) = _
    simp only [procedureFormals, samePool, sameFirst, sameTypes, count]
    rfl
  obtain ⟨_, _, _, _, _, _, _, _, installed⟩ := seen.successfulEnding ok
  rw [installed]
  change earlier.signatures ++ [d.signature] = ProcedureBindings.catalogSignatures
    (ProcedureBindings.append h.procedures item) state.arrayNames.types
  have earlierTable : ProcedureBindings.catalogSignatures h.procedures state.arrayNames.types =
      ProcedureBindings.catalogSignatures state.procedures state.arrayNames.types :=
    (congrArg (ProcedureBindings.catalogSignatures h.procedures ·) header.arrayTypes.symm).trans header.catalogPrefix
  rw [ProcedureBindings.catalogSignatures_append, earlierTable, table, sig, header.arrayTypes]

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
    exact table
  | @procedure next d lengths after unit selected original observed =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    rw [← unit] at ok ⊢
    exact declaredProcedure table original observed ok
  | @expression body next original selected =>
    obtain ⟨rfl, _⟩ := MainDispatch.choose_source selected
    rw [original.installed]
    exact table

end Silver.ScalarFunctions.Initializers.MainCatalog
