module

public import Silver.ProtectedComponentLiteral
public import Silver.ApplicationPackageBodiesUnit
public import Silver.ApplicationPackageDeclarationsExecution

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageNames

/-- In-out metadata and the public frame are retained even when a later
operation or component is rejected. The private frame is discarded on exit. -/
structure State where
  info : Metadata
  outer : ParserState
  inner : ParserState
  name : NameSpan

structure Readers where
  signature : Source → ParserState → Metadata → SignatureResult
  component : Source → ParserState → Metadata → ObjectResult

/-- The protected flag alters the declaration name scope at signature entry.
Formals and the completion of the signature use the same readers as ordinary
package declarations. -/
def protectedSignatureCalls : SignatureCalls :=
  {modelSignatureCalls with fresh := fun text info name => scopedNameFresh text info name true}

def readMemberSignature (text : Source) (outer : ParserState) (info : Metadata) : SignatureResult :=
  match signatureStart protectedSignatureCalls text outer info false with
  | .returned result => result
  | .ready state => finishSignature protectedSignatureCalls text outer false state
  | .loop state =>
      match runSignatureLoop text false state with
      | .returned result => result
      | .ready last => finishSignature protectedSignatureCalls text outer false last

/-- Name freshness is tested at signature entry. Changing its scope cannot
alter a later formal step, even a rejecting step. -/
private theorem formal_step_fresh (calls : SignatureCalls) (fresh) (text : Source) (state : SignatureState) :
    signatureStep {calls with fresh} text false state = signatureStep calls text false state := by
  simp only [signatureStep, readFormalName, readFormalType, storeFormal, finishFormal, duplicateFormal]

private theorem member_formal_loop {text state last}
    (run : SignatureLoop modelSignatureCalls text false state last) :
    SignatureLoop protectedSignatureCalls text false state last := by
  induction run with
  | returned step => exact .returned ((formal_step_fresh ..).trans step)
  | ready step => exact .ready ((formal_step_fresh ..).trans step)
  | next step _ ih => exact .next ((formal_step_fresh ..).trans step) ih

theorem readMemberSignature_exec (text : Source) (outer : ParserState) (info : Metadata) :
    SignatureExec protectedSignatureCalls text outer info false (readMemberSignature text outer info) := by
  unfold SignatureExec readMemberSignature
  cases signatureStart protectedSignatureCalls text outer info false with
  | returned result => rfl
  | ready state => rfl
  | loop state =>
      exact ⟨_, member_formal_loop (runSignatureLoop_exec text false state), rfl⟩

/-- Protected_Component selects Hide_Outer at the declaration name. Local stays
false for the typed suffix, so both Integer and Boolean initializers are read
as static declarations and their computed values are retained. -/
def readComponent (reader : BooleanElaboration.Native.Reader) (text : Source)
    (frame : ParserState) (info : Metadata) : ObjectResult :=
  let calls := modelObjectCalls reader
  let first := calls.skip text frame.position
  let last := calls.nameAfter text first
  let colonEnd := calls.take text last (.symbol ":")
  let constantEnd := calls.take text colonEnd (.word "constant")
  let name : NameSpan := ⟨first, last⟩
  if !calls.validName text name || decide (colonEnd = 0) || !scopedNameFresh text info name true then invalidObject
  else objectTyped calls text frame info first last colonEnd constantEnd false
    {invalidObject with name, frame := calls.hideOuter text frame info name}

def modelReaders (reader : BooleanElaboration.Native.Reader) : Readers :=
  ⟨readMemberSignature, readComponent reader⟩

inductive Step (α β : Type)
  | rejected (info : Metadata)
  | finished (value : β)
  | next (state : α)

def start (text : Source) (outer : ParserState) (info : Metadata) : Step State State :=
  let first := skipAt text (packageWord text outer.position "protected")
  let last := Compose.nameAfter text first
  let name : NameSpan := ⟨first, last⟩
  if info.protectedObject ≠ {} ∨ info.states.length ≠ 0 ∨ info.routines.length ≠ 0 ∨
      packageNameFresh text info name = false then .rejected info
  else
    let outer := {outer with «hiding» := hideName text outer.hiding first last}
    let inner := {outer with position := tokenAfter text last (.word "is")}
    .next ⟨{info with protectedObject := name}, outer, inner, name⟩

def signatureStep (readers : Readers) (text : Source) (state : State) : Step State State :=
  if state.inner.position = 0 ∨ packageWord text state.inner.position "private" ≠ 0 then
    let pos := packageWord text state.inner.position "private"
    if state.info.routines.length = 0 ∨ pos = 0 then .rejected state.info
    else .finished {state with inner := {state.inner with position := pos}}
  else
    let result := readers.signature text state.inner state.info
    let count := result.info.routines.length
    if result.header.position ≤ state.inner.position ∨ count = 0 then .rejected result.info
    else
      let info := {result.info with protectedRoutineCount := count}
      let name := (info.routineAt count).specName
      if !validName (metadataText text) name then .rejected info
      else
        let inner := ApplicationPackageFrames.hideOuter text state.inner info name
        if inner.position = 0 then .rejected info
        else .next {state with info, inner := {inner with position := result.header.position}}

def finishWith (text : Source) (outer : ParserState) (name : NameSpan) (info : Metadata)
    (position : Nat) : SpecificationResult :=
  if info.protectedObject ≠ name ∨ PackageBindings.sameName (metadataText text) name info.protectedSpecEnd = false ∨
      position ≤ outer.position ∨ info.protectedStateCount = 0 ∨ info.protectedStateCount ≠ info.states.length ∨
      info.protectedRoutineCount = 0 ∨ info.protectedRoutineCount ≠ info.routines.length then
    ⟨info, invalidState⟩
  else ⟨info, {outer with position}⟩

def finish (text : Source) (state : State) : SpecificationResult :=
  let first := skipAt text (tokenAfter text state.inner.position (.word "end"))
  let last := Compose.nameAfter text first
  let info : Metadata := {state.info with protectedSpecEnd := ⟨first, last⟩}
  let after := tokenAfter text last (.symbol ";")
  finishWith text state.outer state.name info after

def componentStep (readers : Readers) (text : Source) (state : State) : Step State SpecificationResult :=
  if tokenAfter text state.inner.position (.word "end") ≠ 0 then .finished (finish text state)
  else if state.info.states.length = maxStates then .rejected state.info
  else
    let object := readers.component text state.inner state.info
    if object.frame.position ≤ state.inner.position ∨ object.constantObject = true ∨
        componentLiteral text (hiddenOuter text state.inner) object = false then .rejected state.info
    else
      let cells := state.info.states ++ [ApplicationPackageBodies.stateDeclaration object]
      let info := {state.info with states := cells, protectedStateCount := cells.length}
      .next {state with info, inner := object.frame}

/-- Each realization of the private declaration loop stores the original
initializer span, value and declared type of precisely the cell just read. -/
theorem accepted_component {readers text state next} (accepted : componentStep readers text state = .next next) :
    let object := readers.component text state.inner state.info
    object.constantObject = false ∧ LiteralAt text state.inner object ∧
    state.inner.position < next.inner.position ∧ next.inner = object.frame ∧
    next.outer = state.outer ∧ next.info.states = state.info.states ++ [ApplicationPackageBodies.stateDeclaration object] ∧
    next.info.protectedStateCount = next.info.states.length := by
  unfold componentStep at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  dsimp only at accepted
  split at accepted <;> try contradiction
  rename_i guards
  cases accepted
  simp only [not_or, Nat.not_le, Bool.not_eq_true, Bool.not_eq_false] at guards
  exact ⟨guards.2.1, (componentLiteral_iff ..).mp guards.2.2, guards.1, rfl, rfl, rfl, rfl⟩

private theorem finishWith_accepted {text outer name info position}
    (ok : (finishWith text outer name info position).exports.position ≠ 0) :
    let result := finishWith text outer name info position
    result.info.protectedObject = name ∧
    PackageBindings.sameName (metadataText text) name result.info.protectedSpecEnd = true ∧
    outer.position < result.exports.position ∧
    0 < result.info.states.length ∧ result.info.protectedStateCount = result.info.states.length ∧
    0 < result.info.routines.length ∧ result.info.protectedRoutineCount = result.info.routines.length ∧
    result.exports = {outer with position := result.exports.position} := by
  unfold finishWith at ok ⊢
  dsimp only at ok ⊢
  by_cases bad : info.protectedObject ≠ name ∨ PackageBindings.sameName (metadataText text) name info.protectedSpecEnd = false ∨
      position ≤ outer.position ∨ info.protectedStateCount = 0 ∨ info.protectedStateCount ≠ info.states.length ∨
      info.protectedRoutineCount = 0 ∨ info.protectedRoutineCount ≠ info.routines.length
  · simp only [bad, ↓reduceIte, invalidState] at ok
    exact False.elim (ok rfl)
  · simp only [bad, ↓reduceIte]
    simp only [not_or, Nat.not_le, Bool.not_eq_false] at bad
    obtain ⟨object, closing, advance, hasStates, cells, hasRoutines, ops⟩ := bad
    exact ⟨Classical.byContradiction object, closing, advance, by omega, by omega, by omega, by omega, True.intro⟩

/-- Completion exports only the public cursor. A signature or a private field
can hide earlier declarations within the singleton without hiding them in the
outer package. Both nonempty owner prefixes are complete at this boundary. -/
theorem successful_finish {text state} (accepted : (finish text state).exports.position ≠ 0) :
    let result := finish text state
    result.info.protectedObject = state.name ∧
    PackageBindings.sameName (metadataText text) state.name result.info.protectedSpecEnd = true ∧
    state.outer.position < result.exports.position ∧
    0 < result.info.states.length ∧ result.info.protectedStateCount = result.info.states.length ∧
    0 < result.info.routines.length ∧ result.info.protectedRoutineCount = result.info.routines.length ∧
    result.exports = {state.outer with position := result.exports.position} :=
  finishWith_accepted (text := text) (outer := state.outer) (name := state.name) (by exact accepted)

end Silver.Packages.ProtectedObjects.Specification
