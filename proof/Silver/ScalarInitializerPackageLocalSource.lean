module

public import Silver.ScalarExpressionFunctionPackageOrdinaryNative

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate ApplicationPackageBodies

/-- A source walk of the ordinary local-declaration loop. Each step records
its original formal-name rejection, the exact object call and accumulated reads. -/
inductive LocalsAt (c : OrdinaryCalls) (text : Source) (h : PackageHeader)
    (catalog : Visibility.Catalog) : InitializationFrame → InitializationFrame → Prop
  | done (state : InitializationFrame)
      (opening : c.primitives.takeToken text state.frame.position (.word "begin") ≠ 0) :
      LocalsAt c text h catalog state state
  | step (state final : InitializationFrame)
      (opening : c.primitives.takeToken text state.frame.position (.word "begin") = 0)
      (fresh : (formalIndices h.item).any (fun i => c.primitives.sameName text
        ⟨c.primitives.skipAt text state.frame.position,
          c.primitives.nameAfter text (c.primitives.skipAt text state.frame.position)⟩
        (h.signature.info.parameterAt i).bodyName) ≠ true)
      (advances : state.frame.position < (c.object text state.frame h.signature.info true catalog).result.frame.position)
      (tail : LocalsAt c text h catalog
        {state with
          frame := (c.object text state.frame h.signature.info true catalog).result.frame
          reads := PackageBindings.stateUnion state.reads (c.object text state.frame h.signature.info true catalog).reads}
        final) : LocalsAt c text h catalog state final

/-- Successful traversal constructs the source walk, with no initializer
execution or declaration-check success assumed in its premises. -/
theorem enteredLocals_source {c : OrdinaryCalls} {text h catalog state final}
    (accepted : enteredLocals c text h catalog state = some final) :
    LocalsAt c text h catalog state final := by
  generalize size : maxSourceLength + 1 - state.frame.position = n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    rw [enteredLocals] at accepted
    dsimp only at accepted
    split at accepted
    · rename_i opened
      cases accepted
      exact .done _ opened
    · rename_i unopened
      try dsimp only at accepted
      split at accepted
      · contradiction
      · rename_i fresh
        try dsimp only at accepted
        split at accepted
        · rename_i advances
          let object := c.object text state.frame h.signature.info true catalog
          let next : InitializationFrame := {state with
            frame := object.result.frame
            reads := PackageBindings.stateUnion state.reads object.reads}
          have smaller : maxSourceLength + 1 - next.frame.position < n := by
            rw [← size]
            exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le advances object.cursor) advances
          exact .step state final (Classical.not_not.mp unopened) fresh advances
            (ih _ smaller accepted rfl)
        · contradiction

/-- Local declarations preserve whether the preceding native prefix already
initialized an output. Their read masks are accumulated in source order. -/
theorem LocalsAt.initialized {c text h catalog state final}
    (source : LocalsAt c text h catalog state final) : final.initialized = state.initialized := by
  induction source with
  | done => rfl
  | step _ _ _ _ _ _ ih => exact ih

theorem LocalsAt.prefixes {c text h catalog state final}
    (source : LocalsAt c text h catalog state final) :
    final.prefixCallees = state.prefixCallees ∧ final.prefixAcquires = state.prefixAcquires := by
  induction source with
  | done => exact ⟨rfl, rfl⟩
  | step _ _ _ _ _ _ ih => exact ih

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
