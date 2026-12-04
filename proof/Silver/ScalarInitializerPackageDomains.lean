module

public import Silver.ScalarInitializerPackageObjectPrefix
public import Silver.ScalarInitializerPackageObjectLayout
public import Silver.ApplicationPackageFrameValidity

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Compose Predicate ApplicationPackageDeclarations ApplicationPackageRoutineClosedFrames
open PackageStored

/-- Hide_Outer returns a live frame only after the original Valid_State guard.
This supplies the scalar declaration domain at each reached local initializer. -/
theorem hidden_valid {text : Source} {frame : ParserState} {info : PackageBindings.Metadata}
    {name : PackageBindings.NameSpan}
    (accepted : (ApplicationPackageFrames.hideOuter text frame info name).position ≠ 0) :
    ApplicationPackageFrames.stateValid text (ApplicationPackageFrames.hideOuter text frame info name) = true := by
  dsimp only [ApplicationPackageFrames.hideOuter] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i allowed
    rw [ite_eq_right allowed]
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i value selected
      split at accepted
      · rename_i checked
        rw [ite_eq_left checked]
        exact checked
      · exact False.elim (accepted rfl)

/-- Successful name/type parsing gives the real closed frame, not an assumed
reader domain. Hiding retains capacity and source order, and its explicit
validity test supplies every stored scalar's nonempty/header conditions. -/
theorem local_domains {calls : Calls} {text original info catalog named typed}
    (reader : BooleanElaboration.Native.Reader) (base : calls.base = modelObjectCalls reader)
    (tables : Tables original) (capacity : original.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (rows : RowsBefore original.position original)
    (first : nameStep calls (initial calls text original info true catalog) = some named)
    (second : typeStep calls named = some typed) :
    Tables typed.result.object.frame ∧ ScalarMetadata.HeaderReady typed.result.object.frame.scalarNames ∧
      typed.result.object.frame.scalarNames.length ≤ ArrayBindings.scalarLimit ∧
      RowsBefore original.position typed.result.object.frame := by
  have hidden := name_local_frame rfl first
  have frame := (type_frame second).trans hidden.2.2.1
  have hide : calls.base.hideOuter = ApplicationPackageFrames.hideOuter := by rw [base]; rfl
  rw [hide] at frame hidden
  have live := hidden.2.2.2
  rw [hidden.2.2.1] at live
  rw [frame]
  have kept := ApplicationPackageFrames.Native.hideOuter_rows live
  exact ⟨(hideOuter_retains live).tables tables,
    ApplicationPackageFrames.stateValid_ready (hidden_valid live),
    Nat.le_trans (List.Sublist.length_le kept.1) capacity, rows.hidden live⟩

end Silver.ScalarFunctions.Initializers.PackageObjectNative
