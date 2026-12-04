module

public import Silver.ScalarInitializerCurrentTools
public import Silver.ScalarInitializerApplicationObservations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Predicate Occurrence.Mixed ExpressionFunctions

theorem Reading.observations_of_bodies {context : Context} {sources : ApplicationUnits.Bundle}
    (routines : PackageNative.BodyAgreement (.packed sources .packageBody))
    (locals : Ordinary.LocalBodyAgreement (.packed sources .mainBody))
    (body : MainBlockAgreement (.packed sources .mainBody))
    (one two : Reading context sources) :
    one.checks = two.checks ∧
      (∀ raw, (one.original.runtime raw).effects = (two.original.runtime raw).effects) ∧
      ∀ environment, one.observe environment = two.observe environment :=
  Program.Reading.observations_of_bodies routines locals body one.original two.original

/-- The model's consistency obligation is reduced to the three concrete body
reader families on valid original Bundles. The authoritative endpoint supplies
these facts from native dispatch traces, not from a trusted tool contract. -/
theorem readings_agree_of_bodies (context : Context)
    (routines : ∀ sources : ApplicationUnits.Bundle, sources.Valid → PackageNative.BodyAgreement (.packed sources .packageBody))
    (locals : ∀ sources : ApplicationUnits.Bundle, sources.Valid → Ordinary.LocalBodyAgreement (.packed sources .mainBody))
    (body : ∀ sources : ApplicationUnits.Bundle, sources.Valid → MainBlockAgreement (.packed sources .mainBody)) : ReadingsAgree context := by
  intro sources one two
  have agreement := Reading.observations_of_bodies (routines sources one.program.valid)
    (locals sources one.program.valid) (body sources one.program.valid) one two
  exact ⟨agreement.1, agreement.2.2⟩

theorem model_tool_contract_of_bodies (context : Context)
    (routines : ∀ sources : ApplicationUnits.Bundle, sources.Valid → PackageNative.BodyAgreement (.packed sources .packageBody))
    (locals : ∀ sources : ApplicationUnits.Bundle, sources.Valid → Ordinary.LocalBodyAgreement (.packed sources .mainBody))
    (body : ∀ sources : ApplicationUnits.Bundle, sources.Valid → MainBlockAgreement (.packed sources .mainBody)) :
    ToolContract context (modelTools context) :=
  model_tool_contract_of_agreement context (readings_agree_of_bodies context routines locals body)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
