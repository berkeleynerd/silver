module

public import Silver.ScalarInitializerPackagePhysicalRows
public import Silver.ScalarInitializerPackageDomains

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Occurrence Compose Predicate PackageStored ApplicationPackageRoutineClosedFrames

/-- Removing a declaration's self mask does not change any stored object,
flag or compact-table address used by the following initializer. -/
theorem stored_remask {bound info ctx state before first after}
    (stored : Stored bound info ctx (initializationContext state first after) before) (newFirst newAfter : Nat) :
    Stored bound info ctx (initializationContext state newFirst newAfter) before := by
  exact stored.retain _ stored.arrays rfl rfl rfl (List.Sublist.refl _) (List.Sublist.refl _)

theorem scalar_tables {calls : Calls} {s out : Frame}
    (tables : Tables s.result.object.frame) (read : scalarStep calls s = some out) : Tables out.result.object.frame := by
  dsimp only [scalarStep] at read
  split at read
  · contradiction
  · cases read
    exact ⟨tables.dynamicFirst, tables.names, tables.arrayNames⟩

theorem boolean_tables {calls : Calls} {s out : Frame}
    (tables : Tables s.result.object.frame) (read : booleanStep calls s = some out) : Tables out.result.object.frame := by
  unfold booleanStep at read
  repeat' first | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)
  all_goals try contradiction
  all_goals cases read; exact ⟨tables.dynamicFirst, tables.names, tables.arrayNames⟩

theorem finish_tables {calls : Calls} {s : Frame}
    (tables : Tables s.result.object.frame) (accepted : (finish calls s).object.frame.position ≠ 0) :
    Tables (finish calls s).object.frame := by
  dsimp only [finish] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i present
    rw [ite_eq_right present]
    exact ⟨tables.dynamicFirst, tables.names, tables.arrayNames⟩

theorem scalar_capacity {calls : Calls} {s out : Frame}
    (capacity : s.result.object.frame.scalarNames.length ≤ ScalarExpression.maxBindings)
    (append : calls.base.appendScalar = fun names row => names ++ [row])
    (read : scalarStep calls s = some out) : out.result.object.frame.scalarNames.length ≤ ScalarExpression.maxBindings := by
  dsimp only [scalarStep] at read
  split at read
  · contradiction
  · rename_i accepted
    have notFull : s.result.object.frame.scalarNames.length ≠ ScalarExpression.maxBindings := by
      intro full
      apply accepted
      simp only [full, decide_true, Bool.or_true]
    cases read
    rw [append]
    simp only [List.length_append, List.length_singleton]
    omega

theorem boolean_capacity {calls : Calls} {s out : Frame}
    (capacity : s.result.object.frame.scalarNames.length ≤ ScalarExpression.maxBindings)
    (read : booleanStep calls s = some out) : out.result.object.frame.scalarNames.length ≤ ScalarExpression.maxBindings := by
  unfold booleanStep at read
  repeat' first | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)
  all_goals try contradiction
  all_goals cases read; exact capacity

theorem finish_capacity {calls : Calls} {s : Frame}
    (capacity : s.result.object.frame.scalarNames.length ≤ ScalarExpression.maxBindings)
    (accepted : (finish calls s).object.frame.position ≠ 0) :
    (finish calls s).object.frame.scalarNames.length ≤ ScalarExpression.maxBindings := by
  dsimp only [finish] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i present
    rw [ite_eq_right present]
    exact capacity

/-- At the next original cursor, the completed branch's stored invariant is
seen through the unmasked declaration context; the semicolon changes no table. -/
theorem finish_stored {calls : Calls} {s : Frame} {bound info ctx before first after}
    (stored : Stored bound info ctx (initializationContext s.result.object.frame first after) before)
    (accepted : (finish calls s).object.frame.position ≠ 0) :
    Stored bound info ctx (initializationContext (finish calls s).object.frame 0 0) before := by
  rw [finish_context accepted]
  exact stored_remask stored 0 0

end Silver.ScalarFunctions.Initializers.PackageObjectNative
