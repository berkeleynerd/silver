module

public import Silver.ProtectedMemberTypes
public import Silver.ProtectedComponentTypes
public import Silver.ProtectedMetadataFields
public import Silver.ProtectedSpecificationDomain
public import Silver.ApplicationPackageRoutineFrameContract

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations ApplicationPackageNames
open ApplicationPackageFrames

set_option backward.dsimp.instances true

namespace Types

structure StateTyped (text : Source) (state : State) : Prop where
  info : state.info.Typed
  outer : ReaderFrame text state.outer
  inner : ReaderFrame text state.inner

def ResultTyped (text : Source) (result : SpecificationResult) : Prop :=
  result.info.Typed ∧ ReaderFrame text result.exports

def MemberStepTyped (text : Source) : Step State State → Prop
  | .rejected info => info.Typed
  | .finished state | .next state => StateTyped text state

def ComponentStepTyped (text : Source) : Step State SpecificationResult → Prop
  | .rejected info => info.Typed
  | .finished result => ResultTyped text result
  | .next state => StateTyped text state

private theorem rejected (text : Source) (info : Metadata) (typed : info.Typed) :
    ResultTyped text (rejectedSpecification info) :=
  ⟨typed, ApplicationPackageRoutineFrame.invalid_reader_frame text⟩

private theorem word_bound (text : Source) (position : Nat) (word : String) :
    ValidCursor text (packageWord text position word) := by
  dsimp only [packageWord]
  split
  · exact model_name_valid text _
  · exact Nat.zero_le _

theorem start_typed {text : Source} (valid : ValidText text) (outer : ParserState)
    (framed : ReaderFrame text outer) (info : Metadata) (typed : info.Typed) :
    MemberStepTyped text (start text outer info) := by
  dsimp only [start]
  split
  · exact typed
  · rename_i accepted
    have fresh : packageNameFresh text info
        ⟨skipAt text (packageWord text outer.position "protected"),
          nameAfter text (skipAt text (packageWord text outer.position "protected"))⟩ = true :=
      Bool.of_not_eq_false (fun failed => accepted (Or.inr (Or.inr (Or.inr failed))))
    have named : PackageBindings.validName (metadataText text)
        ⟨skipAt text (packageWord text outer.position "protected"),
          nameAfter text (skipAt text (packageWord text outer.position "protected"))⟩ = true := by
      simp only [packageNameFresh, scopedNameFresh, Bool.and_eq_true, and_assoc] at fresh
      exact fresh.1
    have span := (ApplicationPackageNames.Native.validName_domain named).2
    have hidden := framed.hidden_name (hideName text outer.hiding
      (skipAt text (packageWord text outer.position "protected"))
      (nameAfter text (skipAt text (packageWord text outer.position "protected"))))
    exact ⟨MetadataFields.owner typed _ (MetadataTypes.span valid _ span), hidden,
      hidden.at_position (fixedAfter_result_bound text _ "is" true (by decide))⟩

theorem member_typed (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (state : State) (typed : StateTyped text state) :
    MemberStepTyped text (signatureStep (modelReaders reader) text state) := by
  dsimp only [signatureStep, modelReaders]
  split
  · split
    · exact typed.info
    · exact ⟨typed.info, typed.outer, typed.inner.at_position (word_bound text _ "private")⟩
  · have result := readMemberSignature_typed valid state.inner typed.inner state.info typed.info
    split
    · exact result
    · have counted := MetadataFields.routines result
      split
      · exact counted
      · split
        · exact counted
        · rename_i live
          exact ⟨counted, typed.outer,
            (typed.inner.hide_outer _ _ live).at_position
              (SignatureCursor.scoped_header (readMemberSignature_exec text state.inner state.info))⟩

theorem finish_typed {text : Source} (valid : ValidText text) (state : State)
    (typed : StateTyped text state) : ResultTyped text (finish text state) := by
  let first := skipAt text (tokenAfter text state.inner.position (.word "end"))
  let last := nameAfter text first
  have firstBound : first ≤ maxSourceLength + 1 :=
    Nat.le_trans (model_skip_valid text _ (fixedAfter_result_bound text _ "end" true (by decide)))
      (Nat.add_le_add_right valid.2 1)
  have lastBound : last ≤ maxSourceLength + 1 :=
    Nat.le_trans (model_name_valid text first) (Nat.add_le_add_right valid.2 1)
  have fields := MetadataFields.spec_end typed.info ⟨first,last⟩ ⟨firstBound,lastBound⟩
  dsimp only [finish, finishWith]
  split
  · exact ⟨fields, ApplicationPackageRoutineFrame.invalid_reader_frame text⟩
  · exact ⟨fields, typed.outer.at_position (fixedAfter_result_bound text _ ";" false (by decide))⟩

theorem component_typed (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (state : State) (typed : StateTyped text state) :
    ComponentStepTyped text (componentStep (modelReaders reader) text state) := by
  dsimp only [componentStep, modelReaders]
  split
  · exact finish_typed valid state typed
  · split
    · exact typed.info
    · rename_i capacity
      split
      · exact typed.info
      · rename_i accepted
        have present : (readComponent reader text state.inner state.info).frame.position ≠ 0 := by
          intro zero
          exact accepted (Or.inl (by rw [zero]; omega))
        have fields := readComponent_typed reader valid state.inner typed.inner state.info
          typed.info.2.2.2.1 present
        have room : state.info.states.length < maxStates := by
          have bound := typed.info.2.2.2.2.1
          omega
        exact ⟨MetadataFields.append_cell typed.info _ fields.2 room, typed.outer, fields.1⟩

theorem components_typed (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (state : State) (typed : StateTyped text state) :
    ResultTyped text (readComponents reader text state) := by
  have checked := component_typed reader valid state typed
  cases step : componentStep (modelReaders reader) text state with
  | rejected info =>
    rw [step] at checked
    rw [readComponents, step]
    exact rejected text info checked
  | finished result =>
    rw [step] at checked
    rw [readComponents, step]
    exact checked
  | next following =>
    rw [step] at checked
    rw [readComponents, step]
    exact components_typed reader valid following checked
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := component_progress (reader := reader) ‹_›
  omega

theorem members_typed (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (state : State) (typed : StateTyped text state) :
    ResultTyped text (readMembers reader text state) := by
  have checked := member_typed reader valid state typed
  cases step : signatureStep (modelReaders reader) text state with
  | rejected info =>
    rw [step] at checked
    rw [readMembers, step]
    exact rejected text info checked
  | finished privatePart =>
    rw [step] at checked
    rw [readMembers, step]
    exact components_typed reader valid privatePart checked
  | next following =>
    rw [step] at checked
    rw [readMembers, step]
    exact members_typed reader valid following checked
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := member_progress (reader := reader) ‹_›
  omega

end Types

/-- Every return from the original protected declaration retains native metadata
types and the complete outer reader frame, including partial rejected metadata. -/
theorem read_typed (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (outer : ParserState) (framed : ReaderFrame text outer)
    (info : Metadata) (typed : info.Typed) :
    (read reader text outer info).info.Typed ∧ ReaderFrame text (read reader text outer info).exports := by
  have checked := Types.start_typed valid outer framed info typed
  cases entry : start text outer info with
  | rejected partialInfo =>
    rw [entry] at checked
    rw [read, entry]
    exact ⟨checked, ApplicationPackageRoutineFrame.invalid_reader_frame text⟩
  | finished state =>
    rw [entry] at checked
    rw [read, entry]
    exact Types.members_typed reader valid state checked
  | next state =>
    rw [entry] at checked
    rw [read, entry]
    exact Types.members_typed reader valid state checked

end Silver.Packages.ProtectedObjects.Specification
