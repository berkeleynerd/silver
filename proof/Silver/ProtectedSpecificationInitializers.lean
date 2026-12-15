module

public import Silver.ProtectedSpecificationTypes
public import Silver.ProtectedComponentInitializers
public import Silver.ProtectedPackageOrigins

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations

/-- The member trace carries the original metadata and both parser domains to
the private component entry, including every signature's partial writes. -/
theorem MemberReads.typed {reader text before after} (trace : MemberReads reader text before after)
    (valid : ValidText text) (typed : Types.StateTyped text before) : Types.StateTyped text after := by
  induction trace with
  | @finished state privatePart step =>
    have checked := Types.member_typed reader valid state typed
    rwa [step] at checked
  | @next state following privatePart step _ tail =>
    have checked := Types.member_typed reader valid state typed
    rw [step] at checked
    exact tail checked

/-- Every stored private initializer has its own original read and scope, and
its exact scalar or Boolean result. This is derived through the actual steps. -/
theorem ComponentReads.initializers {reader text state objects result}
    (trace : ComponentReads reader text state objects result) (valid : ValidText text)
    (typed : Types.StateTyped text state) (accepted : result.exports.position ≠ 0) :
    ∀ object ∈ objects, ∃ frame info, ComponentInitialization reader text frame info object := by
  induction trace with
  | rejected => exact False.elim (accepted rfl)
  | finished => simp
  | @next state following objects result step _ tail =>
    have checked := Types.component_typed reader valid state typed
    rw [step] at checked
    have positive : (readComponent reader text state.inner state.info).frame.position ≠ 0 := by
      obtain ⟨_, _, advance, same, _⟩ := accepted_component step
      rw [same] at advance
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance)
    intro object member
    rcases List.mem_cons.mp member with rfl | prior
    · exact ⟨state.inner, state.info, readComponent_initialization reader text state.inner typed.inner state.info positive⟩
    · exact tail checked accepted object prior

/-- The original accepted declaration supplies exact initializer witnesses for
its complete private-cell prefix, without assuming an already-initialized table. -/
theorem DeclarationHistory.initializers {reader text frame info result}
    (history : DeclarationHistory reader text frame info result) (valid : ValidText text)
    (framed : ReaderFrame text frame) (typed : info.Typed) (accepted : result.exports.position ≠ 0) :
    ∀ object ∈ history.objects, ∃ original before, ComponentInitialization reader text original before object := by
  have started := Types.start_typed valid frame framed info typed
  rw [history.entered] at started
  have privateFrame := history.members.typed valid started
  exact history.components.initializers valid privateFrame accepted

end Silver.Packages.ProtectedObjects.Specification
