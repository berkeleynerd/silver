module

public import Silver.ProtectedActionHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open ScalarFunctions (Frame Value ArgumentsFit)
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)
open ScalarProcedures (World)

/-- A checked action runs quietly on every fitting caller world, including
invalid input. Its summary therefore cannot promise a rejection event when
its store and argument domain admit an invocation. -/
theorem CheckedAction.no_invalid_rejection {schema : StateSchema} {body : Body}
    (action : CheckedAction schema body) {globals : Frame} (fit : schema.Fits globals)
    {inputs : List Value} (arguments : ArgumentsFit body.signature.inputTypes inputs) :
    body.summary.rejectsInvalid = false := by
  let world : World := ⟨[], false⟩
  have permitted : world.Fits := PathFacts.Context.initial_invalid maxSourceLength false
  obtain ⟨out, result, ran, _, resultFits⟩ := action.sound world permitted globals fit inputs arguments
  apply Bool.eq_false_iff.mpr
  intro rejecting
  have required := resultFits.2.2.rejected (show world.valid = false from rfl) rejecting
  rw [action.quiet world globals inputs out result ran] at required
  cases required

end Silver.Packages.ProtectedObjects
