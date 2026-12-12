module

public import Silver.ProtectedComponentOrigins
public import Silver.ProtectedSpecificationPost

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations

/-- The signature loop reaches its private part through the original member
steps, retaining the state table while it appends signature and formal rows. -/
inductive MemberReads (reader : BooleanElaboration.Native.Reader) (text : Source) : State → State → Prop
  | finished {state privatePart}
      (step : signatureStep (modelReaders reader) text state = .finished privatePart) :
      MemberReads reader text state privatePart
  | next {state following privatePart}
      (step : signatureStep (modelReaders reader) text state = .next following)
      (tail : MemberReads reader text following privatePart) :
      MemberReads reader text state privatePart

private def memberStates (prior : List PackageBindings.StateDeclaration) : Step State State → Prop
  | .rejected info => info.states = prior
  | .finished state | .next state => state.info.states = prior

private theorem member_states (reader : BooleanElaboration.Native.Reader) (text : Source) (state : State) :
    memberStates state.info.states (signatureStep (modelReaders reader) text state) := by
  have same := (readMemberSignature_exec text state.inner state.info).retains_states
  dsimp only [signatureStep]
  split
  · split <;> rfl
  · split
    · exact same
    · split
      · exact same
      · split
        · exact same
        · exact same

theorem MemberReads.states {reader text before after} (trace : MemberReads reader text before after) :
    after.info.states = before.info.states := by
  induction trace with
  | @finished state privatePart step =>
    have same := member_states reader text state
    rwa [step] at same
  | @next state following privatePart step _ tail =>
    have same := member_states reader text state
    rw [step] at same
    exact tail.trans same

theorem member_trace (reader : BooleanElaboration.Native.Reader) (text : Source) (state : State)
    (accepted : (readMembers reader text state).exports.position ≠ 0) :
    ∃ privatePart objects, MemberReads reader text state privatePart ∧
      ComponentReads reader text privatePart objects (readMembers reader text state) := by
  cases step : signatureStep (modelReaders reader) text state with
  | rejected partialInfo =>
    have stopped : readMembers reader text state = rejectedSpecification partialInfo := by
      rw [readMembers, step]
    rw [stopped] at accepted
    exact False.elim (accepted rfl)
  | finished privatePart =>
    have stopped : readMembers reader text state = readComponents reader text privatePart := by
      rw [readMembers, step]
    rw [stopped]
    obtain ⟨objects, components⟩ := component_trace reader text privatePart
    exact ⟨privatePart, objects, .finished step, components⟩
  | next following =>
    have continued : readMembers reader text state = readMembers reader text following := by
      rw [readMembers, step]
    rw [continued] at accepted ⊢
    obtain ⟨privatePart, objects, members, components⟩ := member_trace reader text following accepted
    exact ⟨privatePart, objects, .next step members, components⟩
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := member_progress (reader := reader) (text := text) (state := state) ‹_›
  omega

/-- The original specification contributes these exact private initializer
reader results, in declaration order, before any protected body is read. -/
structure DeclarationHistory (reader : BooleanElaboration.Native.Reader) (text : Source)
    (frame : ParserState) (info : Metadata) (result : SpecificationResult) where
  entry : State
  privatePart : State
  objects : List ObjectResult
  entered : start text frame info = .next entry
  members : MemberReads reader text entry privatePart
  components : ComponentReads reader text privatePart objects result

private theorem start_empty {text frame info entry} (entered : start text frame info = .next entry) :
    entry.info.states = [] := by
  dsimp only [start] at entered
  split at entered
  · contradiction
  · rename_i allowed
    cases entered
    simp only [not_or] at allowed
    have zero : info.states.length = 0 := by omega
    simpa only [List.length_eq_zero_iff] using zero

/-- Every accepted state cell is the declaration made from its original
initializer result. The trace also carries the literal and mutability checks. -/
theorem DeclarationHistory.cells {reader text frame info result}
    (history : DeclarationHistory reader text frame info result) (accepted : result.exports.position ≠ 0) :
    result.info.states = history.objects.map ApplicationPackageBodies.stateDeclaration ∧
      ∀ object ∈ history.objects, object.constantObject = false ∧
        LiteralInPrefix reader text history.privatePart object := by
  obtain ⟨states, literals⟩ := history.components.accepted accepted
  have empty := history.members.states.trans (start_empty history.entered)
  rw [empty, List.nil_append] at states
  exact ⟨states, literals⟩

theorem declaration_history (reader : BooleanElaboration.Native.Reader) (text : Source)
    (frame : ParserState) (info : Metadata) (accepted : (read reader text frame info).exports.position ≠ 0) :
    Nonempty (DeclarationHistory reader text frame info (read reader text frame info)) := by
  unfold read at accepted ⊢
  cases entered : start text frame info with
  | rejected partialInfo =>
    simp only [entered] at accepted
    exact False.elim (accepted rfl)
  | finished state =>
    dsimp only [start] at entered
    split at entered <;> contradiction
  | next state =>
    simp only [entered] at accepted ⊢
    obtain ⟨privatePart, objects, members, components⟩ := member_trace reader text state accepted
    exact ⟨⟨state, privatePart, objects, entered, members, components⟩⟩

end Silver.Packages.ProtectedObjects.Specification
