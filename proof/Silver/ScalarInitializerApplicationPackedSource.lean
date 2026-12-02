module

public import Silver.ScalarInitializerApplicationExecution
public import Silver.StaticBooleanActualSource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence.Mixed
open BooleanElaboration.Native.SourceImports

/-- The native packer retains the original bytes at all three unit boundaries.
The static reader executes the four bodies selected from Output_Profile. Its
default catalogue can be used with every implementation of the user call. -/
theorem accepted_sources (imports : Imports) (user : ScalarExpression.Native.OutputReader.FlatReader.UserCall)
    (ambient : ApplicationNative.Locals) (specification body main : Source)
    (room : ApplicationUnits.fits specification body main = true) :
    let booleans := Current.Library.canonical BooleanElaboration.Native.SourceChecks.actual_checked user
    let sources := ApplicationUnits.pack specification body main
    let locals := ambient.set .bundle "sources" sources
    let represented := (ApplicationUnits.pack_valid ((ApplicationUnits.fits_iff ..).mp room)).1
    let calls := imports.wrapper booleans.condition sources represented locals
    let answer := ApplicationAdmission.Native.analyzeBody.eval (ApplicationAdmission.Native.modelCallees calls) locals
    answer.accepted = true → ∃ program : Program imports booleans.condition sources represented locals answer,
      Nonempty (Initialization program) ∧ sources.unitSource .packageSpecification = specification ∧
        sources.unitSource .packageBody = body ∧ sources.unitSource .mainBody = main := by
  dsimp only
  intro accepted
  let booleans := Current.Library.canonical BooleanElaboration.Native.SourceChecks.actual_checked user
  let sources := ApplicationUnits.pack specification body main
  let locals := ambient.set .bundle "sources" sources
  have represented := (ApplicationUnits.pack_valid ((ApplicationUnits.fits_iff ..).mp room)).1
  obtain ⟨program, initialized⟩ :=
    accepted_execution booleans BooleanElaboration.Native.SourceChecks.actual_checked imports locals represented accepted
  exact ⟨program, initialized, ApplicationUnits.pack_specification .., ApplicationUnits.pack_body ..,
    ApplicationUnits.pack_main ..⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
