module

public import Silver.ProtectedSpecificationExecution

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageNames

/-- Return from Protected_Spec_At to the outer package loop. A rejected
declaration keeps its partial metadata, and a successful one goes through the
same validity and progress check as an ordinary package declaration. -/
def protectedItem (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) : SpecificationStep :=
  let result := read reader text state.exports state.info
  if result.exports.position = 0 then .returned result
  else continueSpecification (modelSpecificationCalls reader) text state.exports.position
    {state with info := result.info, exports := result.exports}

/-- Package_Spec_At recognizes a protected declaration before dispatching a
routine or an export. After the singleton, only routine declarations and the
package end can succeed. -/
def packageStep (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) : SpecificationStep :=
  let pos := state.exports.position
  if tokenAfter text pos (.word "end") ≠ 0 then .ready state
  else if packageWord text pos "protected" ≠ 0 then protectedItem reader text state
  else if state.info.protectedObject ≠ {} ∧ tokenAfter text pos (.word "function") = 0 ∧
      tokenAfter text pos (.word "procedure") = 0 then .returned (rejectedSpecification state.info)
  else specificationStep (modelSpecificationCalls reader) text state

theorem ordinary_step {reader text state}
    (noObject : state.info.protectedObject = {})
    (ordinary : packageWord text state.exports.position "protected" = 0) :
    packageStep reader text state = specificationStep (modelSpecificationCalls reader) text state := by
  by_cases ended : tokenAfter text state.exports.position (.word "end") = 0
  · simp [packageStep, ordinary, noObject, ended]
  · simp [packageStep, specificationStep, modelSpecificationCalls, ended]

private theorem continue_bound {reader text before state next}
    (step : continueSpecification (modelSpecificationCalls reader) text before state = .next next) :
    before < next.exports.position ∧ next.exports.position ≤ text.length + 1 := by
  unfold continueSpecification at step
  split at step <;> try contradiction
  rename_i ok
  cases step
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at ok
  have valid := Bool.of_not_eq_false ok.2
  change ApplicationPackageFrames.stateValid text state.exports = true at valid
  simp only [ApplicationPackageFrames.stateValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  exact ⟨Nat.lt_of_not_ge ok.1, valid.1⟩

private theorem package_step_progress {reader text state next}
    (step : packageStep reader text state = .next next) :
    state.exports.position < next.exports.position ∧ next.exports.position ≤ text.length + 1 := by
  dsimp only [packageStep] at step
  split at step <;> try contradiction
  rename_i notEnd
  split at step
  · dsimp only [protectedItem] at step
    split at step <;> try contradiction
    exact continue_bound step
  · split at step <;> try contradiction
    exact specificationStep_progress _ _ _ _ step

/-- Total execution for the package loop on original source, including
metadata written before a failing nested declaration returns. -/
def packageLoop (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) : SpecificationResult :=
  match _step : packageStep reader text state with
  | .returned result => result
  | .ready last => finishSpecification (modelSpecificationCalls reader) text last
  | .next following => packageLoop reader text following
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress _step
  omega

def readPackage (reader : BooleanElaboration.Native.Reader) (text : Source) (info : Metadata) :
    SpecificationResult :=
  match specificationStart (modelSpecificationCalls reader) text info with
  | .returned result => result
  | .loop state => packageLoop reader text state

end Silver.Packages.ProtectedObjects.Specification
