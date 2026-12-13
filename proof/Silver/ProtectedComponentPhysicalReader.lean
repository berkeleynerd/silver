module

public import Silver.ProtectedComponentObjectExecution
public import Silver.ProtectedComponentScope
public import Silver.ScalarWorkerPackageGlobalCondition

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ConditionNative.Reached
open ApplicationPackageDeclarations ApplicationPackageNames Packages.ProtectedObjects

attribute [local irreducible] skipAt nameAfter fixedAfter scopedNameFresh PackageBindings.validName
  ApplicationPackageFrames.hideOuter

/-- Execute Package_Object_At on the protected branch with the selected
constraint, Integer and Boolean workers. The equality precedes the component
literal test and covers every failure, including a rejected hidden frame. -/
theorem selected_component (lib : PhysicalLibrary) (static : BooleanElaboration.Native.SourceImports.Current.Library)
    (backing : PackageCompletion.ObjectStorage) {file : OriginalFile}
    (original : file.Valid) (size : ValidText file.prefixBytes) (s : ParserState)
    (reader : ReaderFrame file.prefixBytes s) (scope : PackageNoCalls.GlobalScope file.prefixBytes s)
    (start : file.first ≤ max 1 s.position) (info : PackageBindings.Metadata) :
    PackageObjectNative.run (calls lib.toPhysicalWorkers static.condition backing (flag lib.toPhysicalWorkers backing))
      file.prefixBytes s info false PackageNoCalls.noFunctions true =
      ⟨Specification.readComponent static.condition file.prefixBytes s info, PackageBindings.emptyStateSet⟩ := by
  let text := file.prefixBytes
  let first := skipAt text s.position
  let last := nameAfter text first
  let name : PackageBindings.NameSpan := ⟨first, last⟩
  let colon := fixedAfter text last ":" false
  let constant := fixedAfter text colon "constant" true
  let frame := ApplicationPackageFrames.hideOuter text s info name
  let seed := {invalidObject with name, frame}
  let enter (c : ObjectCalls) :=
    if !PackageBindings.validName (metadataText text) name || decide (colon = 0) ||
        !scopedNameFresh text info name true then invalidObject
    else objectTyped c text s info first last colon constant false seed
  rw [Specification.readComponent_execution]
  apply congrArg (fun out => (⟨out, PackageBindings.emptyStateSet⟩ : PackageObjectNative.Result))
  change enter (calls lib.toPhysicalWorkers static.condition backing (flag lib.toPhysicalWorkers backing)).base =
    enter (modelObjectCalls static.condition)
  dsimp only [enter]
  split
  · rfl
  · rename_i good
    by_cases dead : frame.position = 0
    · simp [objectTyped, seed, dead]
    have valid : PackageBindings.validName (metadataText text) name = true :=
      Bool.of_not_eq_false (fun missing => good (by simp [missing]))
    have span : ValidName text first last := (ApplicationPackageNames.Native.validName_domain valid).2
    have order := nonlocal_type_window (text := text) (last := last)
      (show colon ≠ 0 from fun missing => good (by simp [missing]))
    have retained := reader.hide_outer info name dead
    have hidden := Specification.hidden_scope scope dead
    have misses := Specification.hidden_misses scope dead
    have mask : PackageNoCalls.DeclarationMask text frame first last := ⟨span, misses.1, misses.2⟩
    apply typed_object lib static.condition backing (flag lib.toPhysicalWorkers backing) booleanInitializerAfter
      size s info first last colon constant seed retained span order
    intro p later upper
    have skipped : s.position ≤ first := skipAt_advances text s.position reader.cursor (Nat.ne_of_gt span.1)
    have advance := Nat.le_of_lt (Nat.lt_trans span.2.1 later)
    have inside : file.first ≤ p := Nat.le_trans start
      (Nat.max_le.mpr ⟨Nat.le_trans span.1 advance, Nat.le_trans skipped advance⟩)
    have checked := static.checkedReaders.bodies.determined BooleanElaboration.Native.SourceChecks.actual_checked
      text frame .condition p ⟨size, retained.typed, retained.valid, upper⟩
    change static.condition text frame p = _ at checked
    change acceptsCursor text s.position (static.condition text frame p).after _ ↔
      acceptsCursor text s.position (static.condition text frame p).after _
    rw [checked]
    exact observed_masked_condition lib frame original size retained hidden (backing frame).val
      (backing frame).property p first last s.position mask inside upper

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
end
