module

public import Silver.ScalarInitializerMainRun

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions ApplicationPackages ControlBlocks

/-- Collect the declaration checks carried by this Main execution in order,
followed by the path checks returned by its body checker. -/
theorem Executed.check_inventory {file start info args before rows declarationChecks env after code stores result}
    (source : Executed file start info args before rows declarationChecks env after code stores result) :
    ∃ initial body,
      declarationChecks = some initial ∧
      code.check (contextOf start) localLayout (env.functions.bodies (initialState info.stateSchema))
        ((contextOf start).flow (bodyOf start).facts) = some ⟨(contextOf start).flow after.scan.facts, body⟩ ∧
      ∀ check ∈ initial ++ body.map Predicate.Check.path, check.InFragment := by
  obtain ⟨initial, initialRead, initialSafe⟩ := source.initializers
  obtain ⟨body, bodyRead, bodySafe⟩ := source.checked
  refine ⟨initial, body, initialRead, bodyRead, ?_⟩
  intro check member
  rcases List.mem_append.mp member with first | rest
  · exact initialSafe check first
  · obtain ⟨obligation, present, rfl⟩ := List.mem_map.mp rest
    exact List.all_eq_true.mp bodySafe obligation present

/-- Main's collected checks discharge in at most one step per schema plus
the final step. The enclosing package has its own declaration and routine checks. -/
theorem Executed.inventory_discharge {file start info args before rows declarationChecks env after code stores result}
    (source : Executed file start info args before rows declarationChecks env after code stores result) :
    ∃ initial body,
      declarationChecks = some initial ∧
      code.check (contextOf start) localLayout (env.functions.bodies (initialState info.stateSchema))
        ((contextOf start).flow (bodyOf start).facts) = some ⟨(contextOf start).flow after.scan.facts, body⟩ ∧
      let schemas := initial ++ body.map Predicate.Check.path
      (∀ check ∈ schemas, check.InFragment) ∧
      Semantics.discharge (schemas.map Predicate.Check.toObligation) = true ∧
      ∃ steps, steps ≤ schemas.length + 1 ∧
        Semantics.DischargeSteps (schemas.map Predicate.Check.toObligation) true steps := by
  obtain ⟨initial, body, initialRead, bodyRead, bounded⟩ := source.check_inventory
  let schemas := initial ++ body.map Predicate.Check.path
  have discharged : Semantics.discharge (schemas.map Predicate.Check.toObligation) = true := by
    apply (Semantics.discharge_iff _).mpr
    intro obligation member
    obtain ⟨check, present, rfl⟩ := List.mem_map.mp member
    exact Predicate.Check.fragment_discharge (bounded check present)
  obtain ⟨steps, count, finished⟩ := Semantics.discharge_terminates (schemas.map Predicate.Check.toObligation)
  rw [discharged] at finished
  exact ⟨initial, body, initialRead, bodyRead, bounded, discharged, steps,
    by simpa only [List.length_map] using count, finished⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
