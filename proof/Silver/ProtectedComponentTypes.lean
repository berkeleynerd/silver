module

public import Silver.ProtectedSpecification
public import Silver.ApplicationPackageUnitObjectTypes

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations ApplicationPackageNames

set_option backward.dsimp.instances true

/-- The protected component entry retains the unchanged typed suffix's full
frame and state-row bounds, including the original static initializer result. -/
theorem readComponent_typed (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (frame : ParserState) (framed : ReaderFrame text frame)
    (info : Metadata) (capacity : info.exports.length ≤ maxExports)
    (present : (readComponent reader text frame info).frame.position ≠ 0) :
    ReaderFrame text (readComponent reader text frame info).frame ∧
      (ApplicationPackageBodies.stateDeclaration (readComponent reader text frame info)).Typed := by
  dsimp only [readComponent] at present ⊢
  split at present
  · exact (present rfl).elim
  · rename_i accepted
    rw [ite_eq_right accepted]
    have named : PackageBindings.validName (metadataText text)
        ⟨skipAt text frame.position, nameAfter text (skipAt text frame.position)⟩ = true := by
      apply Bool.of_not_eq_false
      intro failed
      apply accepted
      simp only [modelObjectCalls, failed, Bool.not_false, Bool.true_or]
    have span := (ApplicationPackageNames.Native.validName_domain named).2
    have hidden : (ApplicationPackageFrames.hideOuter text frame info
        ⟨skipAt text frame.position, nameAfter text (skipAt text frame.position)⟩).position ≠ 0 →
        ReaderFrame text (ApplicationPackageFrames.hideOuter text frame info
          ⟨skipAt text frame.position, nameAfter text (skipAt text frame.position)⟩) :=
      fun live => framed.hide_outer info _ live
    have colon := fixedAfter_result_bound text (nameAfter text (skipAt text frame.position)) ":" false (by decide)
    have constant := fixedAfter_result_bound text
      (tokenAfter text (nameAfter text (skipAt text frame.position)) (.symbol ":")) "constant" true (by decide)
    exact ⟨objectTyped_reader_frame reader valid frame info _ _ _ _ false _ hidden span colon constant present,
      ApplicationPackageBodies.objectTyped_state_typed reader valid frame info capacity _ _ _ _ false _
        rfl span hidden colon constant present⟩

end Silver.Packages.ProtectedObjects.Specification
