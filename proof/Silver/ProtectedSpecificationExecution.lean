module

public import Silver.ProtectedSpecification
public import Silver.ApplicationPackageSignatureCursorBounds

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageNames

private theorem cursor_if {text : Source} {condition : Prop} [Decidable condition]
    {yes no : ObjectResult} (left : yes.frame.position ≤ text.length + 1)
    (right : no.frame.position ≤ text.length + 1) :
    (if condition then yes else no).frame.position ≤ text.length + 1 := by
  split <;> assumption

private theorem finish_cursor (reader : BooleanElaboration.Native.Reader) (text : Source)
    (original : ParserState) (object : ObjectResult) :
    (finishObject (modelObjectCalls reader) text original object).frame.position ≤ text.length + 1 := by
  dsimp only [finishObject]
  apply cursor_if
  · exact Nat.zero_le _
  · exact Compose.fixedAfter_result_bound text _ ";" false (by decide)

attribute [local irreducible] finishObject

private theorem scalar_cursor (reader : BooleanElaboration.Native.Reader) (text : Source)
    (original : ParserState) (first last constant : Nat) (object : ObjectResult) (range : ScalarConstraintResult) :
    (objectScalar (modelObjectCalls reader) text original first last constant false object range).frame.position ≤ text.length + 1 := by
  dsimp only [objectScalar]
  apply cursor_if
  · exact Nat.zero_le _
  · exact finish_cursor ..

private theorem boolean_cursor (reader : BooleanElaboration.Native.Reader) (text : Source)
    (original : ParserState) (first last constant : Nat) (object : ObjectResult) :
    (objectBoolean (modelObjectCalls reader) text original first last constant false object).frame.position ≤ text.length + 1 := by
  dsimp only [objectBoolean, objectBooleanFinish]
  repeat' first | exact Nat.zero_le _ | exact finish_cursor .. | apply cursor_if

attribute [local irreducible] objectScalar objectBoolean

private theorem initialized_cursor (reader : BooleanElaboration.Native.Reader) (text : Source)
    (original : ParserState) (first last constant : Nat) (object : ObjectResult) (range : ScalarConstraintResult) :
    (objectInitialized (modelObjectCalls reader) text original first last constant false object range).frame.position ≤ text.length + 1 := by
  dsimp only [objectInitialized]
  apply cursor_if
  · exact Nat.zero_le _
  · apply cursor_if
    · exact scalar_cursor ..
    · exact boolean_cursor ..

attribute [local irreducible] objectInitialized

private theorem typed_cursor (reader : BooleanElaboration.Native.Reader) (text : Source)
    (original : ParserState) (info : Metadata) (first last colon constant : Nat)
    (object : ObjectResult) :
    (objectTyped (modelObjectCalls reader) text original info first last colon constant false object).frame.position ≤
      text.length + 1 := by
  dsimp only [objectTyped]
  apply cursor_if
  · exact Nat.zero_le _
  · apply cursor_if
    · exact Nat.zero_le _
    · apply cursor_if <;> exact initialized_cursor ..

private theorem component_cursor (reader : BooleanElaboration.Native.Reader) (text : Source)
    (frame : ParserState) (info : Metadata) :
    (readComponent reader text frame info).frame.position ≤ text.length + 1 := by
  dsimp only [readComponent]
  apply cursor_if
  · exact Nat.zero_le _
  · exact typed_cursor ..

private theorem signature_progress {readers : Readers} {text state next}
    (bound : ∀ frame info, (readers.signature text frame info).header.position ≤ text.length + 1)
    (step : signatureStep readers text state = .next next) :
    state.inner.position < next.inner.position ∧ next.inner.position ≤ text.length + 1 := by
  dsimp only [signatureStep] at step
  split at step
  · split at step <;> contradiction
  · split at step <;> try contradiction
    rename_i advances
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact ⟨Nat.lt_of_not_ge (fun h => advances (Or.inl h)), bound ..⟩

theorem member_progress {reader text state next}
    (step : signatureStep (modelReaders reader) text state = .next next) :
    state.inner.position < next.inner.position ∧ next.inner.position ≤ text.length + 1 :=
  signature_progress (readers := modelReaders reader)
    (fun frame info => SignatureCursor.scoped_header (readMemberSignature_exec text frame info)) step

theorem component_progress {reader text state next}
    (step : componentStep (modelReaders reader) text state = .next next) :
    state.inner.position < next.inner.position ∧ next.inner.position ≤ text.length + 1 := by
  obtain ⟨_, _, advances, frame, _⟩ := accepted_component step
  have bound : next.inner.position ≤ text.length + 1 := by
    rw [frame]
    exact component_cursor ..
  exact ⟨advances, bound⟩

def readComponents (reader : BooleanElaboration.Native.Reader) (text : Source) (state : State) :
    SpecificationResult :=
  match _step : componentStep (modelReaders reader) text state with
  | .rejected info => rejectedSpecification info
  | .finished result => result
  | .next next => readComponents reader text next
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := component_progress _step
  omega

def readMembers (reader : BooleanElaboration.Native.Reader) (text : Source) (state : State) :
    SpecificationResult :=
  match _step : signatureStep (modelReaders reader) text state with
  | .rejected info => rejectedSpecification info
  | .finished privatePart => readComponents reader text privatePart
  | .next next => readMembers reader text next
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := member_progress (reader := reader) _step
  omega

/-- Total execution from the original package cursor. Every rejected loop
iteration returns the metadata written before rejection. -/
def read (reader : BooleanElaboration.Native.Reader) (text : Source) (frame : ParserState)
    (info : Metadata) : SpecificationResult :=
  match start text frame info with
  | .rejected partialInfo => rejectedSpecification partialInfo
  | .finished state | .next state => readMembers reader text state

end Silver.Packages.ProtectedObjects.Specification
