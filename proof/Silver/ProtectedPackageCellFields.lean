module

public import Silver.ProtectedSpecificationHistory
public import Silver.ProtectedPackageSpecification

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.CellHistory
open Compose PackageBindings ApplicationPackageDeclarations

/-- The specification fields that identify the initialized private prefix. -/
structure Fields where
  owner : NameSpan
  states : List PackageBindings.StateDeclaration
  count : Nat

def fields (info : Metadata) : Fields :=
  ⟨info.protectedObject, info.states, info.protectedStateCount⟩

def stepInfo : SpecificationStep → Metadata
  | .returned result => result.info
  | .ready state | .next state => state.info

def returnedInvalid : SpecificationStep → Prop
  | .returned result => result.exports.position = 0
  | .ready _ | .next _ => True

/-- Ordinary exports and signatures retain the private-prefix fields even on
an early return. A returned ordinary step always rejects its parser frame. -/
theorem ordinary (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState) :
    let step := specificationStep (modelSpecificationCalls reader) text state
    fields (stepInfo step) = fields state.info ∧ returnedInvalid step := by
  have same := congrArg fields (readSignature_exec text state.exports state.info false).retains_fields
  change fields (readSignature text state.exports state.info false).info = fields state.info at same
  dsimp only [specificationStep, specificationRoutine, specificationSubtype, specificationObject,
    appendExport, continueSpecification]
  repeat' first | exact ⟨rfl, rfl⟩ | exact ⟨rfl, trivial⟩ |
    exact ⟨same, rfl⟩ | exact ⟨same, trivial⟩ | split

theorem declaration_rejects_owned (reader : BooleanElaboration.Native.Reader) (text : Source)
    (frame : ParserState) (info : Metadata) (owned : info.protectedObject ≠ {}) :
    read reader text frame info = rejectedSpecification info := by
  have entered : start text frame info = .rejected info := ite_eq_left (Or.inl owned)
  rw [read, entered]

theorem step_rejected (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState) :
    returnedInvalid (packageStep reader text state) := by
  dsimp only [packageStep]
  split
  · trivial
  · split
    · dsimp only [protectedItem]
      split
      · assumption
      · dsimp only [continueSpecification]
        split
        · rfl
        · trivial
    · split
      · rfl
      · exact (ordinary reader text state).2

/-- Once the protected object is installed, a second declaration is rejected
before mutation. All remaining admitted package declarations keep its prefix. -/
theorem owned_step (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState)
    (owned : state.info.protectedObject ≠ {}) :
    fields (stepInfo (packageStep reader text state)) = fields state.info := by
  dsimp only [packageStep]
  split
  · rfl
  · split
    · simp only [protectedItem, declaration_rejects_owned reader text state.exports state.info owned]
      rfl
    · split
      · rfl
      · exact (ordinary reader text state).1

theorem unprotected_step (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState)
    (absent : ApplicationPackageNames.packageWord text state.exports.position "protected" = 0) :
    fields (stepInfo (packageStep reader text state)) = fields state.info := by
  dsimp only [packageStep]
  split
  · rfl
  · simp only [absent, ne_eq, not_true_eq_false, ↓reduceIte]
    split
    · rfl
    · exact (ordinary reader text state).1

theorem finish (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState) :
    fields (finishSpecification (modelSpecificationCalls reader) text state).info = fields state.info := by
  dsimp only [finishSpecification]
  split <;> rfl

theorem owned_loop (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState)
    (owned : state.info.protectedObject ≠ {})
    (accepted : (packageLoop reader text state).exports.position ≠ 0) :
    fields (packageLoop reader text state).info = fields state.info := by
  have retained := owned_step reader text state owned
  have rejected := step_rejected reader text state
  cases step : packageStep reader text state with
  | returned result =>
    have stopped : packageLoop reader text state = result := by rw [packageLoop, step]
    rw [stopped] at accepted
    rw [step] at rejected
    exact False.elim (accepted rejected)
  | ready finalState =>
    have stopped : packageLoop reader text state =
        finishSpecification (modelSpecificationCalls reader) text finalState := by rw [packageLoop, step]
    rw [stopped]
    rw [step] at retained
    exact (finish reader text finalState).trans retained
  | next following =>
    have continued : packageLoop reader text state = packageLoop reader text following := by
      rw [packageLoop, step]
    rw [continued] at accepted ⊢
    rw [step] at retained
    have name : following.info.protectedObject = state.info.protectedObject := congrArg Fields.owner retained
    have present : following.info.protectedObject ≠ {} := fun empty => owned (name.symm.trans empty)
    exact (owned_loop reader text following present accepted).trans retained
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress (reader := reader) (text := text) (state := state) ‹_›
  omega

/-- A continuing protected dispatch really calls the nested reader after the
end-token test, and its metadata is passed unchanged to the remaining loop. -/
theorem protected_next {reader text state following}
    (selected : ApplicationPackageNames.packageWord text state.exports.position "protected" ≠ 0)
    (step : packageStep reader text state = .next following) :
    Compose.tokenAfter text state.exports.position (.word "end") = 0 ∧
      (read reader text state.exports state.info).exports.position ≠ 0 ∧
      following.info = (read reader text state.exports state.info).info := by
  dsimp only [packageStep] at step
  split at step
  · contradiction
  · rename_i notEnd
    have noEnd : Compose.tokenAfter text state.exports.position (.word "end") = 0 := by omega
    dsimp only [protectedItem] at step
    split at step
    · contradiction
    · rename_i accepted
      dsimp only [continueSpecification] at step
      split at step
      · contradiction
      · cases step
        exact ⟨noEnd, accepted, rfl⟩

end Silver.Packages.ProtectedObjects.Specification.CellHistory
