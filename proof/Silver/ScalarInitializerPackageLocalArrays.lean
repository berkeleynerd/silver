module

public import Silver.ScalarInitializerPackageLocalDomains

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Compose Predicate ApplicationPackageDeclarations

/-- Local scalar declarations cannot change named-array type identities in
an earlier function signature, even when Hide_Outer compacts other tables. -/
theorem local_run_arrays {calls : Calls} {text state info catalog}
    (reader : BooleanElaboration.Native.Reader) (base : calls.base = modelObjectCalls reader)
    (accepted : (run calls text state info true catalog).object.frame.position ≠ 0) :
    (run calls text state info true catalog).object.frame.arrayNames = state.arrayNames := by
  obtain ⟨named, typed, value, first, second, parsed, done, _⟩ := source accepted
  have retained :=  local_arrays reader base first second
  have middle : value.result.object.frame.arrayNames = typed.result.object.frame.arrayNames := by
    split at parsed
    · dsimp only [scalarStep] at parsed
      split at parsed
      · contradiction
      · cases parsed; rfl
    · unfold booleanStep at parsed
      repeat' first | (dsimp only [Bind.bind, Option.bind] at parsed) | (split at parsed)
      all_goals try contradiction
      all_goals cases parsed; rfl
  have live : (finish calls value).object.frame.position ≠ 0 := done ▸ accepted
  rw [← done]
  dsimp only [finish] at live ⊢
  split at live
  · exact False.elim (live rfl)
  · rename_i advanced
    rw [ite_eq_right advanced]
    exact middle.trans retained

end Silver.ScalarFunctions.Initializers.PackageObjectNative
