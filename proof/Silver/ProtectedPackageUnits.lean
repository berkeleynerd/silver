module

public import Silver.ProtectedPackageCellFields

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations

namespace PackageUnits

private theorem ordinary_step (reader : BooleanElaboration.Native.Reader)
    (text : Source) (state : SpecificationState) :
    (CellHistory.stepInfo (specificationStep (modelSpecificationCalls reader) text state)).units = state.info.units := by
  have signed := readSignature_units text state.exports state.info false
  dsimp only [specificationStep, specificationRoutine, specificationSubtype, specificationObject,
    appendExport, continueSpecification]
  repeat' first | rfl | exact signed | split

theorem step (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState) :
    (CellHistory.stepInfo (packageStep reader text state)).units = state.info.units := by
  have protectedUnits := (read_post reader text state.exports state.info).1
  dsimp only [packageStep]
  split
  · rfl
  · split
    · dsimp only [protectedItem]
      split
      · exact protectedUnits
      · dsimp only [continueSpecification]
        split <;> exact protectedUnits
    · split
      · rfl
      · exact ordinary_step reader text state

private theorem finish (calls : SpecificationCalls) (text : Source) (state : SpecificationState) :
    (finishSpecification calls text state).info.units = state.info.units := by
  dsimp only [finishSpecification]
  split <;> rfl

theorem loop (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState) :
    (packageLoop reader text state).info.units = state.info.units := by
  have same := step reader text state
  cases selected : packageStep reader text state with
  | returned result =>
    rw [selected] at same
    rw [packageLoop, selected]
    exact same
  | ready finalState =>
    rw [selected] at same
    rw [packageLoop, selected]
    exact (finish _ _ _).trans same
  | next following =>
    rw [selected] at same
    rw [packageLoop, selected]
    exact (loop reader text following).trans same
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress (reader := reader) ‹_›
  omega

private def startInfo : SpecificationStart → Metadata
  | .returned result => result.info
  | .loop state => state.info

private theorem start (calls : SpecificationCalls) (text : Source) (info : Metadata) :
    (startInfo (specificationStart calls text info)).units = info.units := by
  dsimp only [specificationStart]
  split
  · rfl
  · split <;> rfl

end PackageUnits

/-- The complete current specification keeps the original unit-span table,
including every rejected result and partially initialized declaration. -/
theorem readPackage_units (reader : BooleanElaboration.Native.Reader) (text : Source) (info : Metadata) :
    (readPackage reader text info).info.units = info.units := by
  have same := PackageUnits.start (modelSpecificationCalls reader) text info
  cases entered : specificationStart (modelSpecificationCalls reader) text info with
  | returned result =>
    rw [entered] at same
    rw [readPackage, entered]
    exact same
  | loop state =>
    rw [entered] at same
    rw [readPackage, entered]
    exact (PackageUnits.loop reader text state).trans same

end Silver.Packages.ProtectedObjects.Specification
