module

public import Silver.ScalarInitializerPackageObjectGeometry
public import Silver.ScalarInitializerPackageStored

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Compose Predicate ApplicationPackageDeclarations ApplicationPackageRoutineClosedFrames
open PackageStored

/-- A reached local name exposes its actual Hide_Outer result. Name validity,
the colon and the live hidden frame are consequences of the original guards. -/
theorem name_local_frame {calls : Calls} {s out : Frame}
    (localObject : s.localObject = true) (read : nameStep calls s = some out) :
    calls.base.validName s.text ⟨s.first, s.last⟩ = true ∧ s.colonEnd ≠ 0 ∧
      out.result.object.frame = calls.base.hideOuter s.text s.original s.info ⟨s.first, s.last⟩ ∧
      out.result.object.frame.position ≠ 0 := by
  simp only [nameStep, localObject, Bool.true_or, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at read
  split at read
  · contradiction
  · rename_i named
    have valid : calls.base.validName s.text ⟨s.first, s.last⟩ = true := by
      apply Bool.eq_true_of_ne_false
      intro no
      apply named
      simp only [no, Bool.not_false, Bool.true_or]
    have colon : s.colonEnd ≠ 0 := by
      intro zero
      apply named
      simp only [zero, decide_true, Bool.or_true]
    split at read
    · contradiction
    · split at read
      · contradiction
      · rename_i live
        cases read
        exact ⟨valid, colon, rfl, live⟩

/-- Type and constraint checks do not mutate the hidden frame. -/
theorem type_frame {calls : Calls} {s out : Frame} (read : typeStep calls s = some out) :
    out.result.object.frame = s.result.object.frame := by
  unfold typeStep at read
  repeat' first | (solve | cases read <;> rfl) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

theorem scalar_initializer {calls : Calls} {s out : Frame} (read : scalarStep calls s = some out) :
    out.result.object.initFirst = s.result.object.initFirst ∧ out.result.object.name = s.result.object.name := by
  unfold scalarStep at read
  repeat' first | (solve | cases read <;> exact ⟨rfl, rfl⟩) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

theorem boolean_initializer {calls : Calls} {s out : Frame} (read : booleanStep calls s = some out) :
    out.result.object.initFirst = s.result.object.initFirst ∧ out.result.object.name = s.result.object.name := by
  unfold booleanStep at read
  repeat' first | (solve | cases read <;> exact ⟨rfl, rfl⟩) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

/-- The exact successful Hide_Outer compaction preserves stored initializer
facts. Source identities prevent the retained locals from being renumbered. -/
theorem stored_hidden {bound info ctx before} {state : ParserState} {text : Source}
    (stored : Stored bound info ctx (initializationContext state 0 0) before)
    (name : PackageBindings.NameSpan)
    (live : (ApplicationPackageFrames.hideOuter text state info name).position ≠ 0) :
    Stored bound info ctx
      (initializationContext (ApplicationPackageFrames.hideOuter text state info name) name.first name.after) before := by
  have rows := ApplicationPackageFrames.Native.hideOuter_rows live
  have fields := hideOuter_retains live
  apply stored.retain
  · exact fields.2.2.2.trans stored.arrays
  · rfl
  · change decide ((ApplicationPackageFrames.hideOuter text state info name).dynamicFirst ≠ 0) = decide (state.dynamicFirst ≠ 0)
    rw [fields.2.1]
  · change (ApplicationPackageFrames.hideOuter text state info name).names.shape = state.names.shape
    rw [fields.2.2.1]
  · exact rows.1
  · exact rows.2.1

/-- Moving past the declaration's semicolon does not alter any initializer
table or context flag consulted by the following local declaration. -/
theorem finish_context {calls : Calls} {s : Frame}
    (accepted : (finish calls s).object.frame.position ≠ 0) (first after : Nat) :
    initializationContext (finish calls s).object.frame first after =
      initializationContext s.result.object.frame first after := by
  dsimp only [finish] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i live
    rw [ite_eq_right live]
    rfl

end Silver.ScalarFunctions.Initializers.PackageObjectNative
