module

public import Silver.ApplicationPackageObjectExtent
public import Silver.ApplicationPackageObjectFrameOrder
public import Silver.ProtectedSpecificationHistory
public import Silver.ProtectedPackageOrigins
public import Silver.ProtectedApplicationAdmissionHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations ApplicationPackageNames
open ApplicationPackageObjectRows ApplicationPackageBodies

private theorem name_positions {text : Source} {position : Nat}
    (present : nameAfter text (skipAt text position) ≠ 0) :
    position ≤ skipAt text position ∧ 0 < skipAt text position ∧
      skipAt text position < nameAfter text (skipAt text position) ∧
      nameAfter text (skipAt text position) ≤ text.length + 1 := by
  have named := model_name_advances text _ present
  have bounded : nameAfter text (skipAt text position) ≤ text.length + 1 :=
    model_name_valid text (skipAt text position)
  have inputBound : position ≤ text.length + 1 := by
    by_cases active : position ≤ text.length + 1
    · exact active
    · have positive : position ≠ 0 := by omega
      have empty : Cursor.remaining text position = [] := List.drop_eq_nil_of_le (by omega)
      have final : skipAt text position = text.length + 1 := by
        simp [skipAt, positive, Cursor.triviaPosition, empty, Cursor.endPosition, triviaEnd]
      rw [final] at named bounded
      omega
  exact ⟨skipAt_advances text position inputBound (Nat.ne_of_gt named.1), named.1, named.2, bounded⟩

private theorem word_positions {text : Source} {position : Nat} {word : String}
    (present : packageWord text position word ≠ 0) :
    position ≠ 0 ∧ position < packageWord text position word ∧
      packageWord text position word ≤ text.length + 1 := by
  dsimp only [packageWord] at present ⊢
  split at present
  · rename_i recognized
    rw [ite_eq_left recognized]
    have named := name_positions present
    have live : position ≠ 0 := by
      intro zero
      simp [zero, skipAt, nameAfter] at present
    exact ⟨live, Nat.lt_of_le_of_lt named.1 named.2.2.1, named.2.2.2⟩
  · exact False.elim (present rfl)

/-- The actual private reader chooses a scoped name and Hide_Outer entry,
then executes the static typed suffix with Local=false. Its own successful
result consumes beyond the original name and stays within this source. -/
theorem readComponent_positions (reader : BooleanElaboration.Native.Reader) (text : Source)
    (frame : ParserState) (info : Metadata)
    (present : (readComponent reader text frame info).frame.position ≠ 0) :
    let out := readComponent reader text frame info
    frame.position ≤ out.name.first ∧ 0 < out.name.first ∧ out.name.first < out.name.after ∧
      out.name.after < out.frame.position ∧ out.frame.position ≤ text.length + 1 := by
  dsimp only [readComponent] at present
  split at present
  · exact False.elim (present rfl)
  · rename_i allowed
    let name := objectName text frame
    let colon := tokenAfter text name.after (.symbol ":")
    let constant := tokenAfter text colon (.word "constant")
    let seed : ObjectResult :=
      {invalidObject with name, frame := ApplicationPackageFrames.hideOuter text frame info name}
    change (objectTyped (modelObjectCalls reader) text frame info name.first name.after
      colon constant false seed).frame.position ≠ 0 at present
    have same : readComponent reader text frame info =
        objectTyped (modelObjectCalls reader) text frame info name.first name.after colon constant false seed :=
      ite_eq_right allowed
    have colonPresent : fixedAfter text name.after ":" false ≠ 0 := by
      intro missing
      apply allowed
      change (!PackageBindings.validName (metadataText text) name ||
        decide (fixedAfter text name.after ":" false = 0) || !scopedNameFresh text info name true) = true
      simp only [missing, decide_true, Bool.or_true, Bool.true_or]
    have named := name_positions (text := text) (position := frame.position) (fixedAfter_nonzero colonPresent)
    have rows := objectTyped_rows reader text frame info name.first name.after colon constant false seed rfl present
    have ended := objectTyped_colon_extent reader text frame info name.first name.after false seed colonPresent present
    dsimp only
    rw [same, rows.nameEq]
    exact ⟨named.1, named.2.1, named.2.2.1, ended⟩

/-- The private keyword and every successful member step advance the original
cursor. This also excludes a zero entry cursor before component reading. -/
theorem MemberReads.positions {reader text before after}
    (history : MemberReads reader text before after) :
    before.inner.position ≠ 0 ∧ before.inner.position < after.inner.position ∧
      after.inner.position ≤ text.length + 1 := by
  induction history with
  | @finished state privatePart step =>
    dsimp only [signatureStep] at step
    split at step
    · split at step
      · contradiction
      · rename_i allowed
        cases step
        have present : packageWord text state.inner.position "private" ≠ 0 :=
          fun zero => allowed (Or.inr zero)
        exact word_positions present
    · split at step <;> try contradiction
      split at step <;> try contradiction
      split at step <;> contradiction
  | @next state following privatePart step _ ih =>
    have live : state.inner.position ≠ 0 := by
      dsimp only [signatureStep] at step
      split at step
      · split at step <;> contradiction
      · rename_i active
        exact (not_or.mp active).1
    have moved := member_progress step
    exact ⟨live, Nat.lt_trans moved.1 ih.2.1, ih.2.2⟩

private theorem start_position {text outer info entry}
    (entered : start text outer info = .next entry) (present : entry.inner.position ≠ 0) :
    outer.position < entry.inner.position := by
  dsimp only [start] at entered
  split at entered
  · contradiction
  · cases entered
    have opening : fixedAfter text
        (nameAfter text (skipAt text (packageWord text outer.position "protected"))) "is" true ≠ 0 := present
    have namePresent := fixedAfter_nonzero opening
    have named := name_positions namePresent
    have wordPresent : packageWord text outer.position "protected" ≠ 0 := by
      intro zero
      simp [zero, skipAt, nameAfter] at namePresent
    have word := word_positions wordPresent
    have afterName := fixed_window (by decide) opening
    exact Nat.lt_trans word.2.1
      (Nat.lt_trans (Nat.lt_of_le_of_lt named.1 named.2.2.1) afterName.1)

/-- Every retained object is bounded by its own physical reader result. The
ordered relation uses the complete name span, not a spelling comparison. -/
structure ComponentPositions (text : Source) (start : Nat) (objects : List ObjectResult) : Prop where
  spans : ∀ object ∈ objects,
    start ≤ object.name.first ∧ 0 < object.name.first ∧ object.name.first < object.name.after ∧
      object.name.after < object.frame.position ∧ object.frame.position ≤ text.length + 1
  ordered : objects.Pairwise (fun left right => left.name.after < right.name.first)

theorem ComponentPositions.source_order {text start objects}
    (positions : ComponentPositions text start objects) :
    objects.Pairwise (fun left right => left.name.first < right.name.first) := by
  apply List.Pairwise.imp_of_mem _ positions.ordered
  intro left right leftMember _ earlier
  exact Nat.lt_trans (positions.spans left leftMember).2.2.1 earlier

/-- The actual component traversal fixes each successor's input cursor to
the preceding object's result. Acceptance rules out a rejected tail. -/
theorem ComponentReads.positions {reader text state objects result}
    (history : ComponentReads reader text state objects result)
    (accepted : result.exports.position ≠ 0) : ComponentPositions text state.inner.position objects := by
  induction history with
  | rejected => exact False.elim (accepted rfl)
  | finished => exact ⟨by simp, by simp⟩
  | @next state following objects result step _ ih =>
    obtain ⟨_, _, moved, frame, _⟩ := accepted_component step
    have live : (readComponent reader text state.inner state.info).frame.position ≠ 0 := by
      have positive : following.inner.position ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt moved)
      rw [frame] at positive
      exact positive
    have first := readComponent_positions reader text state.inner state.info live
    have rest := ih accepted
    constructor
    · intro object member
      rcases List.mem_cons.mp member with rfl | old
      · exact first
      · have span := rest.spans object old
        exact ⟨Nat.le_trans (Nat.le_of_lt moved) span.1, span.2⟩
    · apply List.pairwise_cons.mpr
      refine ⟨?_, rest.ordered⟩
      intro object member
      have later := (rest.spans object member).1
      rw [frame] at later
      exact Nat.lt_of_lt_of_le first.2.2.2.1 later

theorem DeclarationHistory.private_position {reader text frame info result}
    (history : DeclarationHistory reader text frame info result) :
    frame.position < history.privatePart.inner.position ∧
      history.privatePart.inner.position ≤ text.length + 1 := by
  have members := history.members.positions
  exact ⟨Nat.lt_trans (start_position history.entered members.1) members.2.1, members.2.2⟩

/-- Geometry of the actual stored component declarations. Both defining
endpoints precede the end of the specification text, and the public cursor
before the protected declaration precedes every component. -/
structure StatePositions (text : Source) (cursor : Nat)
    (states : List PackageBindings.StateDeclaration) : Prop where
  ordered : states.Pairwise (fun left right => left.name.first < right.name.first)
  bounds : ∀ state ∈ states,
    cursor < state.name.first ∧ state.name.first < state.name.after ∧ state.name.after ≤ text.length

theorem StatePositions.weaken {text before after states}
    (positions : StatePositions text after states) (earlier : before ≤ after) :
    StatePositions text before states :=
  ⟨positions.ordered, fun state member =>
    ⟨Nat.lt_of_le_of_lt earlier (positions.bounds state member).1, (positions.bounds state member).2⟩⟩

/-- StateDeclaration preserves each original defining span. No table-wide
spelling-uniqueness or executable-prefix premise is used to obtain this order. -/
theorem DeclarationHistory.positions {reader text frame info result}
    (history : DeclarationHistory reader text frame info result)
    (accepted : result.exports.position ≠ 0) : StatePositions text frame.position result.info.states := by
  have objects := history.components.positions accepted
  have first := history.private_position
  rw [(history.cells accepted).1]
  constructor
  · simpa only [List.pairwise_map, stateDeclaration] using objects.source_order
  · intro state member
    obtain ⟨object, included, rfl⟩ := List.mem_map.mp member
    have span := objects.spans object included
    change frame.position < object.name.first ∧ object.name.first < object.name.after ∧
      object.name.after ≤ text.length
    exact ⟨Nat.lt_of_lt_of_le first.1 span.1, span.2.2.1, by omega⟩

/-- The current package origin retains the exact private state list even
after its outer package loop has consumed later routine declarations. -/
theorem PrivatePrefix.positions {reader text initial result}
    (witness : PrivatePrefix reader text initial result) :
    StatePositions text witness.before.exports.position result.info.states := by
  have states := congrArg CellHistory.Fields.states witness.preserved
  change result.info.states = (read reader text witness.before.exports witness.before.info).info.states at states
  rw [states]
  exact witness.declaration.positions witness.accepted

theorem PrivatePrefix.public_before {reader text initial result}
    (witness : PrivatePrefix reader text initial result) (order : FrameOrder witness.before.exports) :
    (∀ row ∈ integerRows witness.before.exports, ∀ state ∈ result.info.states, row.first < state.name.first) ∧
      (∀ row ∈ flagRows witness.before.exports, ∀ state ∈ result.info.states, row.first < state.name.first) := by
  have positions := witness.positions
  exact ⟨fun row member state included =>
    Nat.lt_trans (order.1.before row member) (positions.bounds state included).1,
    fun row member state included =>
    Nat.lt_trans (order.2.before row member) (positions.bounds state included).1⟩

/-- Both current specification routes have ordered, source-bounded state
rows: ordinary specifications have no cells; the protected route supplies its
actual declaration history. -/
theorem PackageHistory.component_positions {reader text info result}
    (history : PackageHistory reader text info result) : StatePositions text 0 result.info.states := by
  cases history.origin with
  | ordinary _ empty => rw [empty]; exact ⟨by simp, by simp⟩
  | declared witness => exact witness.positions.weaken (Nat.zero_le _)

end Silver.Packages.ProtectedObjects.Specification

namespace Silver.ApplicationAdmission.Current
open Packages.ProtectedObjects

theorem ParsedPackage.component_positions {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    Specification.StatePositions (sources.prefix .packageSpecification) 0 parsed.specification.info.states :=
  parsed.specificationHistory.component_positions

end Silver.ApplicationAdmission.Current
