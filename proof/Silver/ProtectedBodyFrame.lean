module

public import Silver.ApplicationPackageDeclarationsModel

@[expose] public section

namespace Silver.Packages.ProtectedObjects.BodyFrame
open Compose PackageBindings ApplicationPackageNames ApplicationPackageDeclarations
open ApplicationPackageFrames

/-- The header and footer run on the package body prefix. The comparison uses
original positions retained by the declaration reader in the package spec. -/
def headerName (text : Source) (position : Nat) : NameSpan :=
  let first := skipAt text (packageWord text (packageWord text position "protected") "body")
  ⟨first, nameAfter text first⟩

def footerName (text : Source) (position : Nat) : NameSpan :=
  let first := skipAt text (tokenAfter text position (.word "end"))
  ⟨first, nameAfter text first⟩

def memberFrame (text : Source) (info : Metadata) (frame : ParserState) (name : NameSpan) : Option ParserState :=
  if !validName (metadataText text) name then none else
    let inner := hideOuter text frame info name
    if inner.position = 0 then none else some inner

def componentMark (cell : PackageBindings.StateDeclaration) : PackageTypeResult :=
  ⟨cell.typeName, cell.typeName.after, cell.kind, cell.declaredBounds, cell.typeIdentity⟩

def componentFrame (text : Source) (info : Metadata) (frame : ParserState) (cell : PackageBindings.StateDeclaration) :
    Option ParserState := do
  let inner ← memberFrame text info frame cell.name
  let appended := appendFormal inner cell.name (componentMark cell) .inputOutput
  if appended.position = 0 ∨ stateValid text appended ≠ true then none else some appended

/-- `hideOuter` compacts existing bindings of the same spelling before the new
component is appended. Elements of every retained table still point to their
original source positions. -/
theorem memberFrame_read {text info prior name frame}
    (accepted : memberFrame text info prior name = some frame) :
    validName (metadataText text) name = true ∧ frame = hideOuter text prior info name ∧
      frame.position = prior.position ∧ frame.scalarNames.Sublist prior.scalarNames ∧
      frame.booleanNames.Sublist prior.booleanNames ∧ frame.subtypeNames.items.Sublist prior.subtypeNames.items := by
  unfold memberFrame at accepted
  split at accepted
  · contradiction
  · rename_i nameValid
    dsimp only at accepted
    split at accepted
    · contradiction
    · rename_i present
      cases Option.some.inj accepted
      exact ⟨by simpa using nameValid, rfl, Native.hideOuter_frame present⟩

/-- The private frame contains an ordinary writable bare scalar at precisely
the spec declaration span. Its Integer working and declared intervals are
both the declared interval even when its initializer is a singleton. -/
theorem componentFrame_read {text info prior cell frame}
    (accepted : componentFrame text info prior cell = some frame) :
    let inner := hideOuter text prior info cell.name
    frame.position = prior.position ∧ stateValid text frame = true ∧
    ((cell.kind = .integer ∧ frame.scalarNames = inner.scalarNames ++
      [⟨cell.name.first, cell.name.after, cell.declaredBounds, false, cell.declaredBounds, true, 0, 0⟩] ∧
      frame.booleanNames = inner.booleanNames) ∨
     (cell.kind = .boolean ∧ frame.booleanNames = inner.booleanNames ++
      [⟨cell.name.first, cell.name.after, true, 0, 0, false, false⟩] ∧ frame.scalarNames = inner.scalarNames)) := by
  obtain ⟨inner, read, appended⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, eq, position, _⟩ := memberFrame_read read
  dsimp only at appended ⊢
  split at appended
  · contradiction
  · rename_i passed
    cases Option.some.inj appended
    have live := (not_or.mp passed).1
    have valid := Classical.not_not.mp (not_or.mp passed).2
    rw [← eq]
    by_cases integer : (componentMark cell).kind = .integer ∧ inner.scalarNames.length < ScalarExpression.maxBindings
    · have added : appendFormal inner cell.name (componentMark cell) .inputOutput =
            {inner with scalarNames := inner.scalarNames ++
              [⟨cell.name.first, cell.name.after, cell.declaredBounds, false, cell.declaredBounds, true, 0, 0⟩]} :=
        ite_eq_left integer
      rw [added] at valid ⊢
      exact ⟨position, valid, Or.inl ⟨integer.1, rfl, rfl⟩⟩
    · by_cases boolean : (componentMark cell).kind = .boolean ∧ inner.booleanNames.length < BooleanBindings.maxBindings
      · have added : appendFormal inner cell.name (componentMark cell) .inputOutput =
              {inner with booleanNames := inner.booleanNames ++
                [⟨cell.name.first, cell.name.after, true, 0, 0, false, false⟩]} :=
          (ite_eq_right integer).trans (ite_eq_left boolean)
        rw [added] at valid ⊢
        exact ⟨position, valid, Or.inr ⟨boolean.1, rfl, rfl⟩⟩
      · simp only [appendFormal, integer, boolean, ↓reduceIte, not_true_eq_false] at live

/-- Successful traversal retains each intermediate frame in declaration order.
These are parser frames at the same body position, not executing stores. -/
inductive Frames {α : Type} (step : ParserState → α → Option ParserState) :
    ParserState → List α → ParserState → Prop
  | nil (frame) : Frames step frame [] frame
  | cons {frame head rest middle final} (read : step frame head = some middle)
      (readRest : Frames step middle rest final) : Frames step frame (head :: rest) final

theorem frames_iff {α : Type} (step : ParserState → α → Option ParserState) (items : List α)
    (before after : ParserState) : items.foldlM step before = some after ↔ Frames step before items after := by
  induction items generalizing before with
  | nil =>
    constructor
    · intro same
      cases Option.some.inj same
      exact .nil _
    · intro history
      cases history
      rfl
  | cons head tail ih =>
    constructor
    · intro parsed
      obtain ⟨middle, read, rest⟩ := Option.bind_eq_some_iff.mp parsed
      exact .cons read ((ih middle).mp rest)
    · intro history
      cases history with
      | cons read rest => exact Option.bind_eq_some_iff.mpr ⟨_, read, (ih _).mpr rest⟩

def memberNames (info : Metadata) : List NameSpan :=
  (List.range' 1 info.protectedRoutineCount).map (fun index => (info.routineAt index).specName)

def componentRows (info : Metadata) : List PackageBindings.StateDeclaration :=
  (List.range' 1 info.protectedStateCount).map info.stateAt

/-- A rejected inner declaration retains the matched name in the in-out
metadata. The package's outer binding frame is never populated with cells. -/
def enter (text : Source) (outer : ParserState) (info : Metadata) : Metadata × Option ParserState :=
  let name := headerName text outer.position
  let inner := {outer with position := tokenAfter text name.after (.word "is")}
  if inner.position = 0 ∨ sameName (metadataText text) name info.protectedObject ≠ true ∨
      info.protectedStateCount = 0 ∨ info.protectedStateCount ≠ info.states.length ∨
      info.protectedRoutineCount = 0 ∨ info.protectedRoutineCount > info.routines.length ∨ info.completed ≠ 0 then
    (info, none)
  else
    let saved := {info with protectedBodyName := name}
    (saved, ((memberNames saved).foldlM (memberFrame text saved) inner).bind fun hidden =>
      (componentRows saved).foldlM (componentFrame text saved) hidden)

structure Entry (text : Source) (outer : ParserState) (info saved : Metadata) (inner : ParserState) : Prop where
  spelling : sameName (metadataText text) (headerName text outer.position) info.protectedObject = true
  starts : tokenAfter text (headerName text outer.position).after (.word "is") ≠ 0
  empty : info.completed = 0
  components : 0 < info.protectedStateCount ∧ info.protectedStateCount = info.states.length
  routines : 0 < info.protectedRoutineCount ∧ info.protectedRoutineCount ≤ info.routines.length
  name : saved = {info with protectedBodyName := headerName text outer.position}
  frames : ∃ hidden, Frames (memberFrame text saved)
    {outer with position := tokenAfter text (headerName text outer.position).after (.word "is")} (memberNames saved) hidden ∧
    Frames (componentFrame text saved) hidden (componentRows saved) inner

theorem enter_iff {text outer info saved inner} :
    enter text outer info = (saved, some inner) ↔ Entry text outer info saved inner := by
  constructor
  · simp only [enter]
    split
    · intro impossible
      cases impossible
    · rename_i eligible
      intro entered
      obtain ⟨updated, read⟩ := Prod.mk.inj entered
      subst saved
      obtain ⟨hidden, names, cells⟩ := Option.bind_eq_some_iff.mp read
      simp only [not_or, ne_eq, Decidable.not_not] at eligible
      refine ⟨eligible.2.1, eligible.1, eligible.2.2.2.2.2.2, ?_, ?_, rfl,
        hidden, (frames_iff ..).mp names, (frames_iff ..).mp cells⟩
      · exact ⟨Nat.pos_of_ne_zero eligible.2.2.1, eligible.2.2.2.1⟩
      · exact ⟨Nat.pos_of_ne_zero eligible.2.2.2.2.1, Nat.le_of_not_gt eligible.2.2.2.2.2.1⟩
  · rintro ⟨spelling, starts, empty, components, routines, savedName, hidden, names, cells⟩
    simp only [enter]
    rw [ite_eq_right (by
      intro bad
      rcases bad with h | h | h | h | h | h | h
      · exact starts h
      · exact h spelling
      · exact (Nat.ne_of_gt components.1) h
      · exact h components.2
      · exact (Nat.ne_of_gt routines.1) h
      · exact (Nat.not_lt_of_ge routines.2) h
      · exact h empty)]
    rw [← savedName]
    apply congrArg (Prod.mk saved)
    exact Option.bind_eq_some_iff.mpr ⟨hidden, (frames_iff ..).mpr names, (frames_iff ..).mpr cells⟩

end Silver.Packages.ProtectedObjects.BodyFrame
