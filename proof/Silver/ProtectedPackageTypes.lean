module

public import Silver.ProtectedSpecificationTypes
public import Silver.ProtectedPackageSpecification
public import Silver.ApplicationPackageSpecificationMetadataTypes

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations ApplicationPackageNames

namespace PackageTypes
open SpecificationMetadataTypes

set_option backward.dsimp.instances true

theorem protected_item (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (state : SpecificationState) (typed : StateTyped text state) :
    StepTyped text (protectedItem reader text state) := by
  have result := read_typed reader valid state.exports typed.2 state.info typed.1
  dsimp only [protectedItem]
  split
  · exact result
  · exact continue_state reader text _ _ result.1 result.2.typed

theorem step (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (state : SpecificationState) (typed : StateTyped text state) :
    StepTyped text (packageStep reader text state) := by
  dsimp only [packageStep]
  split
  · exact typed
  · split
    · exact protected_item reader valid state typed
    · split
      · exact rejected text state.info typed.1
      · exact SpecificationMetadataTypes.step reader valid state typed

theorem loop (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (state : SpecificationState) (typed : StateTyped text state) :
    ResultTyped text (packageLoop reader text state) := by
  have checked := step reader valid state typed
  cases chosen : packageStep reader text state with
  | returned result =>
    rw [chosen] at checked
    rw [packageLoop, chosen]
    exact checked
  | ready finished =>
    rw [chosen] at checked
    rw [packageLoop, chosen]
    exact SpecificationMetadataTypes.finish reader text finished checked
  | next following =>
    rw [chosen] at checked
    rw [packageLoop, chosen]
    exact loop reader valid following checked
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress (reader := reader) ‹_›
  omega

end PackageTypes

/-- The current package reader retains native metadata types and the complete
output frame on every path, including protected declarations and partial exits. -/
theorem readPackage_typed (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (info : Metadata) (typed : info.Typed) :
    (readPackage reader text info).info.Typed ∧ ReaderFrame text (readPackage reader text info).exports := by
  have checked := SpecificationMetadataTypes.start reader valid info typed
  cases entry : specificationStart (modelSpecificationCalls reader) text info with
  | returned result =>
    rw [entry] at checked
    rw [readPackage, entry]
    exact checked
  | loop state =>
    rw [entry] at checked
    rw [readPackage, entry]
    exact PackageTypes.loop reader valid state checked

end Silver.Packages.ProtectedObjects.Specification
