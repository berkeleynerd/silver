module

public import Silver.ProtectedPackageTypes
public import Silver.ProtectedSpecificationInitializers

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations

/-- Each actual outer dispatch supplies the native domains for the following
entry; a protected declaration's initializer scopes are reached, not assumed. -/
theorem PackagePrefix.typed {reader text before after} (trace : PackagePrefix reader text before after)
    (valid : ValidText text) (typed : SpecificationMetadataTypes.StateTyped text before) :
    SpecificationMetadataTypes.StateTyped text after := by
  induction trace with
  | here => exact typed
  | @next state following last step _ tail =>
    have checked := PackageTypes.step reader valid state typed
    rw [step] at checked
    exact tail checked

/-- The accepted package's private prefix retains a witness for every original
initializer, including the scope in which its value was computed. -/
theorem PrivatePrefix.initializers {reader text initial result}
    (witness : PrivatePrefix reader text initial result) (valid : ValidText text)
    (typed : SpecificationMetadataTypes.StateTyped text initial) :
    ∀ object ∈ witness.declaration.objects,
      ∃ frame info, ComponentInitialization reader text frame info object := by
  have reached := witness.path.typed valid typed
  exact witness.declaration.initializers valid reached.2 reached.1 witness.accepted

/-- The ordinary origin has no private cells. The protected origin is fully
initialized by the original specification before the package body starts. -/
def PackageOrigin.Initialized {reader text initial result} : PackageOrigin reader text initial result → Prop
  | .ordinary _ _ => True
  | .declared witness => ∀ object ∈ witness.declaration.objects,
      ∃ frame info, ComponentInitialization reader text frame info object

theorem PackageHistory.initialized {reader text info result}
    (history : PackageHistory reader text info result) (valid : ValidText text) (typed : info.Typed) :
    history.origin.Initialized := by
  have entered := SpecificationMetadataTypes.start reader valid info typed
  rw [history.entered] at entered
  cases origin : history.origin with
  | ordinary => trivial
  | declared witness => exact witness.initializers valid entered

/-- The wrapper's accepted specification supplies its original initialized
prefix automatically from native input domains and the actual read result. -/
theorem readPackage_initialized (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (info : Metadata) (typed : info.Typed)
    (owner : info.protectedObject = {}) (empty : info.states = [])
    (accepted : (readPackage reader text info).exports.position ≠ 0) :
    ∃ history : PackageHistory reader text info (readPackage reader text info), history.origin.Initialized := by
  obtain ⟨history⟩ := readPackage_history reader text info owner empty accepted
  exact ⟨history, history.initialized valid typed⟩

end Silver.Packages.ProtectedObjects.Specification
