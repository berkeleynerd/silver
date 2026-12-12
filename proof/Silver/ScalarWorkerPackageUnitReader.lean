module

public import Silver.ScalarWorkerPackageCompletionReader
public import Silver.ScalarWorkerPackageGlobalReader
public import Silver.ScalarInitializerApplicationInputs
public import Silver.ApplicationPackageProcedureStorage
public import Silver.ProtectedPackageUnitHistory

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageUnit
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions PackageNative
open ConditionNative.Reached ApplicationUnits ApplicationAdmission ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ApplicationPackageInitializers ApplicationPackageNames ApplicationPackageExportRows
open ApplicationPackageSourceBridge (WrapperStorage)
open MainPhysical.Application

/-- Both package object loops install the selected global condition reader.
The routine loop uses the same physical workers for its completions. -/
def calls (w : PhysicalWorkers) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength) (backing : PackageCompletion.ObjectStorage)
    (admit : PackageGlobals.BooleanReader := booleanInitializerAfter) : UnitCalls :=
  {unitReaders reader (PackageCompletion.completion w file length reader imports.cells backing imports.ordinary) with
    objectAt := fun text state info _ => (PackageGlobals.read w reader backing admit text state info).object}

def read (w : PhysicalWorkers) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (represented : sources.Representable) (storage : WrapperStorage)
    (backing : PackageCompletion.ObjectStorage) (text : Source) (exports : ParserState) (info : PackageBindings.Metadata)
    (admit : PackageGlobals.BooleanReader := booleanInitializerAfter) : BodyResult :=
  let c := calls w imports reader (.packed sources .packageBody) (bodyLength represented) backing admit
  let locals := unitLocals storage.unit text exports info
  Packages.ProtectedObjects.PackageUnit.read c locals

private theorem completion_bound (w : PhysicalWorkers) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength) (backing : PackageCompletion.ObjectStorage)
    (text : Source) (globals : ParserState) (info : PackageBindings.Metadata) :
    ((calls w imports reader file length backing).completionAt text globals info).globals.position ≤ text.length + 1 := by
  let expression := PackageCompletion.expression w file
  let routine := PackageCompletion.completionCalls w file length reader imports.cells backing imports.ordinary
  let h := ExpressionFunctions.packageHeader text globals info
  let out := Packages.ProtectedObjects.Completion.run expression routine text globals info
  change out.globals.position ≤ _
  by_cases zero : out.globals.position = 0
  · rw [zero]
    exact Nat.zero_le _
  obtain ⟨_, _, _, _, arm, executed, installed⟩ := Packages.ProtectedObjects.Completion.accepted_arm zero
  rw [show out = arm.install h globals from installed]
  change arm.value.following ≤ _
  unfold Packages.ProtectedObjects.Completion.arm at executed
  split at executed
  · unfold Packages.ProtectedObjects.Completion.expression at executed
    split at executed
    · contradiction
    · obtain ⟨value, parsed, same⟩ := Option.map_eq_some_iff.mp executed
      cases same
      unfold PackageNative.expressionResult at parsed
      split at parsed
      · contradiction
      · cases parsed
        dsimp only [expression, PackageCompletion.expression, NativeBody.implementation, NativeBody.Tree.eval]
        split
        · exact Nat.zero_le _
        · dsimp only [NativeBody.close]
          split
          · exact Nat.zero_le _
          · exact fixedAfter_result_bound text _ ";" false (by decide)
  · obtain ⟨_, _, _, _, _, _, _, ending⟩ := Packages.ProtectedObjects.Completion.ordinary_source executed
    obtain ⟨value, parsed, same⟩ := Option.map_eq_some_iff.mp ending
    cases same
    obtain ⟨_, _, written⟩ := PackageNative.checkedEnding_source parsed
    rw [written]
    exact fixedAfter_result_bound text _ ";" false (by decide)

/-- The current protected shell terminates for every physical callback
result. Both completion loops use the final source-token cursor bound. -/
theorem total (w : PhysicalWorkers) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength) (backing : PackageCompletion.ObjectStorage)
    (locals : ApplicationNative.Locals) (admit : PackageGlobals.BooleanReader := booleanInitializerAfter) :
    let c := calls w imports reader file length backing admit
    ∃ after, ApplicationPackageUnit.Native.currentBody.eval (ApplicationPackageUnit.Native.modelFunctions c)
      (ApplicationPackageUnit.Native.modelProcedures c) ((locals .source "text").length + 2) locals = some after := by
  apply Packages.ProtectedObjects.PackageUnit.body_total
  · intro position
    exact fixedAfter_result_bound _ _ ";" false (by decide)
  · intro frame info
    exact PackageGlobals.read_bound w reader backing admit (locals .source "text") frame info
  · exact completion_bound w imports reader file length backing _

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageUnit
end
