module

public import Silver.ProtectedPackageSpecification
public import Silver.ProtectedSpecificationPost

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageNames

private def stepInfo : SpecificationStep → Metadata
  | .returned result => result.info
  | .ready state | .next state => state.info

private def returnInvalid : SpecificationStep → Prop
  | .returned result => result.exports.position = 0
  | .next _ | .ready _ => True

private theorem ordinary_shape (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) :
    let step := specificationStep (modelSpecificationCalls reader) text state
    (stepInfo step).protectedObject = state.info.protectedObject ∧ returnInvalid step := by
  have object := congrArg Metadata.protectedObject
    (readSignature_exec text state.exports state.info false).retains_fields
  change (readSignature text state.exports state.info false).info.protectedObject = state.info.protectedObject at object
  dsimp only [specificationStep, specificationRoutine, specificationSubtype, specificationObject,
    appendExport, continueSpecification]
  repeat' first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ |
    exact ⟨object, rfl⟩ | exact ⟨object, trivial⟩ | split

/-- An accepted result with an empty owner can be traced through precisely the
ordinary native dispatches. This uses the parser cursor at each step. The bytes
outside those positions may contain any permitted comments or identifiers. -/
private def ordinaryPath (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) : SpecificationStep → Prop
  | .returned result => result.exports.position = 0
  | .ready next => state.info.protectedObject = next.info.protectedObject ∧
    specificationStep (modelSpecificationCalls reader) text state = .ready next
  | .next next => next.info.protectedObject = {} → state.info.protectedObject = {} ∧
    specificationStep (modelSpecificationCalls reader) text state = .next next

private theorem ordinary_path (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) :
    ordinaryPath reader text state (packageStep reader text state) := by
  dsimp only [packageStep]
  split
  · rename_i ended
    refine ⟨rfl, ?_⟩
    change (if tokenAfter text state.exports.position (.word "end") ≠ 0 then _ else _) = _
    exact ite_eq_left ended
  · split
    · dsimp only [protectedItem]
      split
      · assumption
      · rename_i success
        have owner := ((read_post reader text state.exports state.info).2.2 success).2.2.2.1
        dsimp only [continueSpecification]
        split
        · rfl
        · exact fun empty => False.elim (owner empty)
    · split
      · rfl
      · have exactStep := ordinary_shape reader text state
        cases eqn : specificationStep (modelSpecificationCalls reader) text state with
        | returned result => rw [eqn] at exactStep; exact exactStep.2
        | ready next => rw [eqn] at exactStep; exact ⟨exactStep.1.symm, eqn⟩
        | next next =>
          rw [eqn] at exactStep
          exact fun empty => ⟨exactStep.1.symm.trans empty, eqn⟩

private theorem finish_owner (calls : SpecificationCalls) (text : Source) (state : SpecificationState) :
    (finishSpecification calls text state).info.protectedObject = state.info.protectedObject := by
  dsimp only [finishSpecification]
  split <;> rfl

private theorem ordinary_history (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) :
    let result := packageLoop reader text state
    result.exports.position ≠ 0 → result.info.protectedObject = {} →
    state.info.protectedObject = {} ∧ ∃ final,
      SpecificationLoop (modelSpecificationCalls reader) text state (.ready final) ∧
      finishSpecification (modelSpecificationCalls reader) text final = result := by
  dsimp only
  have path := ordinary_path reader text state
  rw [packageLoop]
  split
  · rename_i step
    rw [step] at path
    exact fun ok _ => False.elim (ok path)
  · rename_i final step
    rw [step] at path
    intro _ empty
    exact ⟨path.1.trans ((finish_owner ..).symm.trans empty), final, .ready path.2, rfl⟩
  · rename_i next step
    rw [step] at path
    intro ok empty
    obtain ⟨nextEmpty, final, tail, finished⟩ := ordinary_history reader text next ok empty
    obtain ⟨owner, actual⟩ := path nextEmpty
    exact ⟨owner, final, .next actual tail, finished⟩
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress (reader := reader) (text := text) (state := state) ‹_›
  omega

theorem accepted_ordinary (reader : BooleanElaboration.Native.Reader) (text : Source) (info : Metadata)
    (accepted : (readPackage reader text info).exports.position ≠ 0)
    (ordinary : (readPackage reader text info).info.protectedObject = {}) :
    readPackage reader text info = readSpecification reader text info := by
  dsimp only [readPackage] at accepted ordinary ⊢
  dsimp only [readSpecification]
  cases start : specificationStart (modelSpecificationCalls reader) text info with
  | returned _ => rfl
  | loop state =>
    simp only [start] at accepted ordinary
    obtain ⟨_, final, run, finish⟩ := ordinary_history reader text state accepted ordinary
    dsimp only
    rw [(runSpecificationLoop_exec reader text state).unique run]
    exact finish.symm

end Silver.Packages.ProtectedObjects.Specification
