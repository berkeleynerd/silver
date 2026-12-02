module

public import Silver.ScalarInitializerPackedFunctionWrites
public import Silver.ScalarCallCatalogDeclarations
public import Silver.ScalarCallSelectedBodies
public import Silver.ScalarInitializerHeaderPhysicalSite

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.CatalogDeclarations
open Compose Packages Predicate PackageBindings ApplicationPackageDeclarations

/-- Only the signature and effects are read by the declaration projection.
The runtime dispatch and its body remain those of the accepted mixed prefix. -/
def summaryRow (entry : RoutineEffects) : SummaryRoutineEntry :=
  ⟨⟨⟨entry.signature, [], [], Initializers.localLayout, [], []⟩, ⟨.empty, {}⟩, ⟨[], [], []⟩⟩, entry.effects⟩

def packageRows (effects : EffectEnvironment) : List SummaryRoutineEntry := effects.map summaryRow

theorem packageRows_summaries (effects : EffectEnvironment) :
    (packageRows effects).map SummaryRoutineEntry.summary = effects := by
  simp [packageRows, List.map_map, Function.comp_def, summaryRow, SummaryRoutineEntry.summary]

/-- At every package ordinal, including zero, procedures, and future slots,
the physical signature catalogue and the summary-based scalar reader see
the same first formal and signature. -/
theorem package_lookup_selected (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment)
    (definitions : List Definition) (entries : List SummaryRoutineEntry) (capture : Frame)
    (summaries : entries.map SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (capacity : catalog.library.completed ≤ catalog.library.routines.length)
    (readOnly : CompletedFunctionWrites catalog.library) (id : Nat) :
    ((lookup catalog types (.packageFunction id)).map Body.declaration) =
      ((selectedBodies catalog definitions entries capture (.packageFunction id)).map Body.declaration) := by
  cases id with
  | zero => rfl
  | succ index =>
    let info := catalog.library
    by_cases active : index < info.completed
    · have inside : index < info.routines.length := Nat.lt_of_lt_of_le active capacity
      let item := info.routines[index]
      have native : info.routineAt (index + 1) = item := by
        simp only [Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some, item]
      have source := ApplicationPackageCalls.completedEnvironment_lookup info (index + 1)
        (Nat.zero_lt_succ index) active capacity
      rw [← summaries] at source
      simp only [Packages.lookupRoutine, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one, List.getElem?_map] at source
      obtain ⟨entry, found, summary⟩ := Option.map_eq_some_iff.mp source
      have row : Packages.lookupRoutine entries (index + 1) = some entry := by simpa [Packages.lookupRoutine] using found
      have sig := congrArg RoutineEffects.signature summary
      change entry.routine.definition.signature = (info.routineAt (index + 1)).signature info at sig
      rw [native] at sig
      have first : (sourceSignature catalog (.packageFunction (index + 1))).formalFirst = item.formalFirst :=
        congrArg Routine.formalFirst native
      have fromNative : info.routines[index]? = some item := List.getElem?_eq_getElem inside
      cases kind : item.kind with
      | procedure =>
        simp only [Routine.signature, kind] at sig
        simp [lookup, selectedBodies, summaryBody, active, info, fromNative, row, sig, Routine.signature, kind]
      | function =>
        have writes := congrArg (fun r : RoutineEffects => r.effects.writes) summary
        change entry.effects.writes = info.effectCells (info.routineAt (index + 1)).mayWrite at writes
        rw [readOnly _ (Nat.zero_lt_succ _) active (native ▸ kind)] at writes
        simp [Metadata.effectCells, ApplicationPackageEffects.emptyStateSet_get] at writes
        simp [lookup, selectedBodies, summaryBody, active, info, fromNative, row, sig, first, writes,
          Routine.signature, kind, Body.ofPackage, declarationBody, Body.declaration]
    · have length : entries.length = info.completed := by
        simpa [ApplicationPackageCalls.completedEnvironment, List.length_take, Nat.min_eq_left capacity, info] using
          congrArg List.length summaries
      have absent : Packages.lookupRoutine entries (index + 1) = none := by
        simp [Packages.lookupRoutine, List.getElem?_eq_none (by omega : entries.length ≤ index)]
      simp [lookup, selectedBodies, summaryBody, active, info, absent]

/-- Match the local and completed package declarations read by a physical scalar operand. -/
theorem physicalDeclarations (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment)
    (within : catalog.library.completed ≤ catalog.library.routines.length) (writes : CompletedFunctionWrites catalog.library) :
    let rows := CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment catalog.library)
    SameDeclarations (CatalogDeclarations.lookup catalog types) (selectedBodies catalog (Initializers.MainPhysical.signatureRows catalog types) rows emptyFrame) := by
  intro rows id
  cases id with
  | localFunction i => exact Initializers.MainPhysical.localDeclaration _ _ _ _ _ (Initializers.MainPhysical.signatureRows_match ..) i
  | packageFunction i =>
    exact CatalogDeclarations.package_lookup_selected catalog types _ rows emptyFrame
      (CatalogDeclarations.packageRows_summaries _) within writes i

end Silver.ScalarFunctions.Occurrence.CatalogDeclarations
