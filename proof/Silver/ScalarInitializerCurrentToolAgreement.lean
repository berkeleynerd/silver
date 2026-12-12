module

public import Silver.ScalarInitializerCurrentTools
public import Silver.ProtectedCurrentReadingAgreement
public import Silver.ProtectedInitializerAgreement

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Predicate Occurrence.Mixed ExpressionFunctions

/-- The Current source histories determine every package installation, Main
body and initializer check, for all independent readings of the same bundle. -/
theorem Reading.observations {context : Context} {sources : ApplicationUnits.Bundle}
    (one two : Reading context sources) :
    one.checks = two.checks ∧
      (∀ raw, (one.original.runtime raw).effects = (two.original.runtime raw).effects) ∧
      ∀ environment, one.observe environment = two.observe environment := by
  rcases one with ⟨represented, accepted, valid, program, original, initialization⟩
  rcases two with ⟨represented', accepted', valid', program', original', initialization'⟩
  cases program.unique program'
  cases original.unique original'
  have components := (initialization Bindings.emptyValues [] true).specificationValues.componentChecks_unique
    (initialization' Bindings.emptyValues [] true).specificationValues
  exact ⟨congrArg (fun checks => checks ++ original.checks) components, fun _ => rfl, fun _ => rfl⟩

theorem readings_agree (context : Context) : ReadingsAgree context := by
  intro sources one two
  have agreement := one.observations two
  exact ⟨agreement.1, agreement.2.2⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
