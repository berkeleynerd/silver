module

public import Silver.ProtectedSpecificationPost

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageFrames

/-- The original precondition on the outer parser frame suffices for the
frame returned by Protected_Spec_At, including the rejected path. -/
theorem read_valid (reader : BooleanElaboration.Native.Reader) (text : Source) (outer : ParserState)
    (info : Metadata) (incoming : stateValid text outer = true) :
    stateValid text (read reader text outer info).exports = true := by
  let result := read reader text outer info
  obtain ⟨_, rejected, accepted⟩ := read_post reader text outer info
  by_cases zero : result.exports.position = 0
  · rw [rejected zero]
    exact invalid_state_valid text
  · obtain ⟨same, _, bound, _⟩ := accepted zero
    rw [same]
    simp only [ApplicationPackageFrames.stateValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at incoming ⊢
    exact ⟨bound, incoming.2⟩

end Silver.Packages.ProtectedObjects.Specification
