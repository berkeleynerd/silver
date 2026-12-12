module

public import Silver.ProtectedSpecificationExecution
public import Silver.ApplicationPackageDeclarationsSignatureStates

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageNames

/-- A rejecting declaration returns the invalid frame and the metadata written
before rejection. A successful one changes only the public cursor after the
object name was hidden, and both private prefixes are complete and nonempty. -/
private structure ResultAt (text : Source) (state : State) (result : SpecificationResult) : Prop where
  units : result.info.units = state.info.units
  rejected : result.exports.position = 0 → result.exports = invalidState
  accepted : result.exports.position ≠ 0 →
    result.info.protectedObject = state.name ∧
    sameName (metadataText text) state.name result.info.protectedSpecEnd = true ∧
    state.outer.position < result.exports.position ∧ result.exports.position ≤ text.length + 1 ∧
    0 < result.info.states.length ∧ result.info.protectedStateCount = result.info.states.length ∧
    0 < result.info.routines.length ∧ result.info.protectedRoutineCount = result.info.routines.length ∧
    result.exports = {state.outer with position := result.exports.position}

private theorem rejected_at {text : Source} {state : State} {info : Metadata} (units : info.units = state.info.units) :
    ResultAt text state (rejectedSpecification info) :=
  ⟨units, fun _ => rfl, fun nonzero => False.elim (nonzero rfl)⟩

private theorem transport {text before after result}
    (property : ResultAt text after result) (units : after.info.units = before.info.units)
    (outer : after.outer = before.outer) (name : after.name = before.name) :
    ResultAt text before result := by
  refine ⟨property.units.trans units, property.rejected, ?_⟩
  simpa only [outer, name] using property.accepted

private theorem closed (text : Source) (state : State) : ResultAt text state (finish text state) := by
  have afterBound : tokenAfter text (Compose.nameAfter text (skipAt text
      (tokenAfter text state.inner.position (.word "end")))) (.symbol ";") ≤ text.length + 1 :=
    fixedAfter_result_bound text _ ";" false (by decide)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [finish, finishWith]
    split <;> rfl
  · dsimp only [finish, finishWith]
    split
    · exact fun _ => rfl
    · rename_i valid
      intro zero
      simp only [not_or, Nat.not_le] at valid
      exact False.elim ((Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) valid.2.2.1)) zero)
  · intro ok
    obtain ⟨owner, closing, progress, cells, count, ops, routines, frame⟩ := successful_finish ok
    refine ⟨owner, closing, progress, ?_, cells, count, ops, routines, frame⟩
    dsimp only [finish, finishWith]
    split
    · exact Nat.zero_le _
    · exact afterBound

private def componentProperty (text : Source) (state : State) : Step State SpecificationResult → Prop
  | .rejected info => info.units = state.info.units
  | .finished result => ResultAt text state result
  | .next next => next.info.units = state.info.units ∧ next.outer = state.outer ∧ next.name = state.name

private theorem component_property (reader : BooleanElaboration.Native.Reader) (text : Source) (state : State) :
    componentProperty text state (componentStep (modelReaders reader) text state) := by
  dsimp only [componentStep]
  split
  · exact closed text state
  · split
    · rfl
    · split
      · rfl
      · exact ⟨rfl, rfl, rfl⟩

private theorem components_result (reader : BooleanElaboration.Native.Reader) (text : Source) (state : State) :
    ResultAt text state (readComponents reader text state) := by
  have retained := component_property reader text state
  rw [readComponents]
  split
  · rename_i step
    rw [step] at retained
    exact rejected_at retained
  · rename_i step
    rw [step] at retained
    exact retained
  · rename_i next step
    rw [step] at retained
    exact transport (components_result reader text next) retained.1 retained.2.1 retained.2.2
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := component_progress (reader := reader) (text := text) (state := state) ‹_›
  omega

private def memberProperty (state : State) : Step State State → Prop
  | .rejected info => info.units = state.info.units
  | .finished next | .next next =>
    next.info.units = state.info.units ∧ next.outer = state.outer ∧ next.name = state.name

private theorem member_property (reader : BooleanElaboration.Native.Reader) (text : Source) (state : State) :
    memberProperty state (signatureStep (modelReaders reader) text state) := by
  have units := (readMemberSignature_exec text state.inner state.info).retains_units
  dsimp only [signatureStep]
  split
  · split
    · rfl
    · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact units
    · split
      · exact units
      · split
        · exact units
        · exact ⟨units, rfl, rfl⟩

private theorem members_result (reader : BooleanElaboration.Native.Reader) (text : Source) (state : State) :
    ResultAt text state (readMembers reader text state) := by
  fun_induction readMembers reader text state
  · rename_i state _ step
    have preserved := member_property reader text state
    rw [step] at preserved
    exact rejected_at preserved
  · rename_i state _ step
    have preserved := member_property reader text state
    rw [step] at preserved
    exact transport (components_result ..) preserved.1 preserved.2.1 preserved.2.2
  · rename_i state _ step tail
    have preserved := member_property reader text state
    rw [step] at preserved
    exact transport tail preserved.1 preserved.2.1 preserved.2.2

/-- The postcondition on the original in-out arguments of Protected_Spec_At,
including its unit identities on every exit and the two accepted prefix sizes. -/
theorem read_post (reader : BooleanElaboration.Native.Reader) (text : Source) (outer : ParserState)
    (info : Metadata) :
    let result := read reader text outer info
    result.info.units = info.units ∧
    (result.exports.position = 0 → result.exports = invalidState) ∧
    (result.exports.position ≠ 0 →
      ApplicationPackageFrames.stateValid text result.exports = ApplicationPackageFrames.stateValid text
        {outer with position := result.exports.position} ∧
      outer.position < result.exports.position ∧ result.exports.position ≤ text.length + 1 ∧
      result.info.protectedObject ≠ {} ∧
      0 < result.info.states.length ∧ result.info.protectedStateCount = result.info.states.length ∧
      0 < result.info.routines.length ∧ result.info.protectedRoutineCount = result.info.routines.length) := by
  let first := skipAt text (packageWord text outer.position "protected")
  let name : NameSpan := ⟨first, Compose.nameAfter text first⟩
  let publicFrame := {outer with «hiding» := hideName text outer.hiding name.first name.after}
  let state : State := ⟨{info with protectedObject := name}, publicFrame,
    {publicFrame with position := tokenAfter text name.after (.word "is")}, name⟩
  by_cases bad : info.protectedObject ≠ {} ∨ info.states.length ≠ 0 ∨ info.routines.length ≠ 0 ∨
      packageNameFresh text info name = false
  · have stopped : start text outer info = .rejected info := ite_eq_left bad
    simp only [read, stopped]
    exact ⟨rfl, fun _ => rfl, fun nonzero => False.elim (nonzero rfl)⟩
  · have entered : start text outer info = .next state := ite_eq_right bad
    simp only [read, entered]
    have property := members_result reader text state
    refine ⟨property.units, property.rejected, ?_⟩
    intro ok
    obtain ⟨owner, closing, advance, bound, cells, count, ops, routines, frame⟩ := property.accepted ok
    refine ⟨?_, advance, bound, ?_, cells, count, ops, routines⟩
    · conv => lhs; rw [frame]
      rfl
    · intro empty
      rw [← owner, empty] at closing
      simp [sameName, validName, metadataText] at closing

/-- Protected members and components stay in their private frame. On success
the original public frame changes only its hidden name and final cursor. -/
theorem read_exports (reader : BooleanElaboration.Native.Reader) (text : Source)
    (outer : ParserState) (info : Metadata)
    (accepted : (read reader text outer info).exports.position ≠ 0) :
    let first := skipAt text (packageWord text outer.position "protected")
    let name : NameSpan := ⟨first, Compose.nameAfter text first⟩
    (read reader text outer info).exports =
      {outer with
        position := (read reader text outer info).exports.position
        «hiding» := hideName text outer.hiding name.first name.after} := by
  let first := skipAt text (packageWord text outer.position "protected")
  let name : NameSpan := ⟨first, Compose.nameAfter text first⟩
  let publicFrame := {outer with «hiding» := hideName text outer.hiding name.first name.after}
  let state : State := ⟨{info with protectedObject := name}, publicFrame,
    {publicFrame with position := tokenAfter text name.after (.word "is")}, name⟩
  by_cases bad : info.protectedObject ≠ {} ∨ info.states.length ≠ 0 ∨ info.routines.length ≠ 0 ∨
      packageNameFresh text info name = false
  · have stopped : start text outer info = .rejected info := ite_eq_left bad
    simp only [read, stopped] at accepted
    exact False.elim (accepted rfl)
  · have entered : start text outer info = .next state := ite_eq_right bad
    simp only [read, entered] at accepted ⊢
    exact ((members_result reader text state).accepted accepted).2.2.2.2.2.2.2.2

end Silver.Packages.ProtectedObjects.Specification
