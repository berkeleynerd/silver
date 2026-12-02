module

public import Silver.ScalarOutputGroupMark
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.GroupScan.Native.Contracts
open Silver.SourceBridge

def cursorHeader := expectedTokens "(Text : String; State : Group_Cursor) return Boolean"
def cursorBody := expectedTokens "State.Position <= Text'Last + 1 and then (State.Position = 0 or else State.Leading_Groups + State.Nested < State.Position)"
def textBound := expectedTokens "Text'First = 1 and then Text'Length in 1 .. Max_Source_Length"
def stepHeader := expectedTokens "(Text : String; State : Group_Cursor; Mark : Group_Mark) return Group_Cursor"
def modelHeader := expectedTokens "(Text : String; State : Group_Cursor; Mark : Group_Mark) return Boolean"
def loopHeader := expectedTokens "(Text : String; Start : Literal_Position; Mark : Group_Mark) return Boolean"

def stepContract := stepHeader ++ expectedTokens "with Global => null, Pre =>" ++ textBound ++
  expectedTokens "and then Valid_Group_Cursor (Text, State), Post => Valid_Group_Cursor (Text, Group_Mark_Step'Result) and then (Group_Mark_Step'Result.Position = 0 or else Group_Mark_Step'Result.Position > State.Position)"
def modelContract := modelHeader ++ expectedTokens "with Ghost => Static, Global => null, Pre =>" ++ textBound ++
  expectedTokens "and then Valid_Group_Cursor (Text, State), Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position)"
def modelTokens := expectedTokens "declare Next : constant Group_Cursor := Group_Mark_Step (Text, State, Mark); begin (if Next.Position = 0 then Next.Found else Group_Mark_Model (Text, Next, Mark))"
def loopContract := loopHeader ++ expectedTokens "with Global => null, Pre =>" ++ textBound ++
  expectedTokens "and then Start <= Text'Last + 1, Post => (Static => Group_Contains'Result = Group_Mark_Model (Text, (Start, 0, 0, Mark = Boolean_Operator, False), Mark))"

structure Checked (tokens : List String) : Prop where
  marks : typeDeclaration "group_mark" tokens = some (expectedTokens "(Boolean_Operator, Index_Range, Matching_Close)")
  cursor : Silver.Lexical.SourceBridge.recordDeclaration "group_cursor" tokens = some (expectedTokens "record Position : Literal_Position; Leading_Groups, Nested : Natural range 0 .. Max_Source_Length; At_Start, Found : Boolean; end record")
  noMark : Source.declaration "no_group_mark" tokens = some (expectedTokens "constant Group_Cursor := (0, 0, 0, False, False)")
  hasMark : Source.declaration "has_group_mark" tokens = some (expectedTokens "constant Group_Cursor := (0, 0, 0, False, True)")
  validityHeader : functionHeader "valid_group_cursor" "is" tokens = some cursorHeader
  validity : expressionDeclaration "valid_group_cursor" tokens = some (cursorBody, expectedTokens "with Pre =>" ++ textBound)
  step : functionHeader "group_mark_step" ";" tokens = some stepContract
  model : functionHeader "group_mark_model" ";" tokens = some modelContract
  modelImpl : functionHeader "group_mark_model" "is" tokens = some modelHeader
  modelBody : Source.expressionBody "group_mark_model" tokens = some modelTokens
  loop : functionHeader "group_contains" ";" tokens = some loopContract

/-- The original result record retains Found on every nonterminal update. A
terminal replaces the entire record with one of the two named constants. -/
structure Record extends CursorState where
  found : Bool

def Valid (text : Source) (s : CursorState) : Prop :=
  s.position ≤ text.length + 1 ∧ (s.position = 0 ∨ s.leading + s.nested < s.position)

def Record.Typed (s : Record) : Prop :=
  s.position ≤ maxSourceLength + 1 ∧ s.leading ≤ maxSourceLength ∧ s.nested ≤ maxSourceLength

def terminal (found : Bool) : Record := ⟨⟨0, 0, 0, false⟩, found⟩

def nextRecord (s : Record) : Step → Record
  | .finished yes => terminal yes
  | .next next => ⟨next, s.found⟩

def physicalStep (text : Source) (s : Record) (mark : Mark) := nextRecord s (Native.step text s.toCursorState mark)

private theorem advance_depth {s mark after token next} (moved : advance s mark after token = .next next) :
    next.leading + next.nested ≤ s.leading + s.nested + 1 := by
  cases token <;> simp only [advance] at moved <;> (repeat' split at moved) <;> cases moved <;> simp <;> omega

theorem next_valid {text : Source} {s next : CursorState} {m : Mark} (valid : Valid text s)
    (moved : Native.step text s m = .next next) : Valid text next ∧ s.position < next.position := by
  rw [step_projection] at moved
  split at moved
  · contradiction
  · rename_i after token emitted
    have span := nextToken_extent valid.1 emitted
    have position := advance_position moved
    have depth := advance_depth moved
    have nonzero : s.position ≠ 0 := by
      intro zero
      simp [nextToken, Compose.skipAt, zero] at emitted
    have prior := valid.2.resolve_left nonzero
    exact ⟨⟨by omega, .inr (by omega)⟩, by omega⟩

theorem step_post {text : Source} {s : Record} (m : Mark) (valid : Valid text s.toCursorState) :
    Valid text (physicalStep text s m).toCursorState ∧
      ((physicalStep text s m).position = 0 ∨ s.position < (physicalStep text s m).position) := by
  unfold physicalStep
  cases chosen : Native.step text s.toCursorState m with
  | finished yes => exact ⟨⟨Nat.zero_le _, .inl rfl⟩, .inl rfl⟩
  | next row =>
    have h := next_valid valid chosen
    exact ⟨h.1, .inr h.2⟩

def modelBody (recurse : Record → Bool) (text : Source) (s : Record) (m : Mark) : Bool :=
  let next := physicalStep text s m
  if next.position = 0 then next.found else recurse next

/-- Any interpretation of the ghost declaration's own body agrees with the
executable loop. The proof also works with Found set on entry. -/
theorem model_eq (text : Source) (size : text.length ≤ maxSourceLength) (m : Mark) (model : Record → Bool)
    (equation : ∀ s, Valid text s.toCursorState → s.Typed → model s = Contracts.modelBody model text s m)
    (s : Record) (valid : Valid text s.toCursorState) (typed : s.Typed) :
    model s = loop text m s.toCursorState valid.1 := by
  rw [equation s valid typed]
  cases chosen : Native.step text s.toCursorState m with
  | finished yes =>
    have done : loop text m s.toCursorState valid.1 = yes := by rw [loop]; split <;> grind
    rw [done]
    simp only [modelBody, physicalStep, chosen, nextRecord, terminal, ↓reduceIte]
  | next row =>
    have h := next_valid valid chosen
    have nz : row.position ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h.2)
    have more : loop text m s.toCursorState valid.1 = loop text m row h.1.1 := by
      rw [loop]
      split
      · grind
      · rename_i other taken
        have same := Step.next.inj (taken.symm.trans chosen)
        subst other
        rfl
    have nextTyped : (⟨row, s.found⟩ : Record).Typed := by
      change row.position ≤ maxSourceLength + 1 ∧ row.leading ≤ maxSourceLength ∧ row.nested ≤ maxSourceLength
      have depth := h.1.2.resolve_left nz
      have upper := h.1.1
      omega
    rw [more]
    simpa only [modelBody, physicalStep, chosen, nextRecord, ite_eq_right nz] using
      model_eq text size m model equation ⟨row, s.found⟩ h.1 nextTyped
termination_by text.length + 1 - s.position
decreasing_by have within := valid.1; have upper := h.1.1; change text.length + 1 - row.position < _; omega

theorem Checked.loop_model {tokens} (checked : Checked tokens) (text : Source)
    (size : text.length ≤ maxSourceLength) (m : Mark) (p : Nat) (within : p ≤ text.length + 1)
    (model : Record → Bool) (equation : ∀ s, Valid text s.toCursorState → s.Typed →
      model s = Contracts.modelBody model text s m) :
    Source.expressionBody "group_mark_model" tokens = some modelTokens ∧
    model ⟨⟨p, 0, 0, decide (m = .booleanOperator)⟩, false⟩ = contains text p m := by
  let s : Record := ⟨⟨p, 0, 0, decide (m = .booleanOperator)⟩, false⟩
  have valid : Valid text s.toCursorState := ⟨within, by change p = 0 ∨ 0 + 0 < p; omega⟩
  have typed : s.Typed := ⟨Nat.le_trans within (Nat.succ_le_succ size), Nat.zero_le _, Nat.zero_le _⟩
  refine ⟨checked.modelBody, ?_⟩
  exact (model_eq text size m model equation s valid typed).trans ((loop_eq text m s.toCursorState within).trans
    (by simp only [contains, dite_eq_left within]; rfl))

end Silver.ScalarFunctions.Occurrence.Mixed.GroupScan.Native.Contracts
