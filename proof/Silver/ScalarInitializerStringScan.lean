module

public import Silver.ScalarOutputTextTrace

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Compose Occurrence.Mixed NativeText

/-- The fields touched by a successful operand step. Delimiters and grouping
change the parser cursor, depth and control flags without changing these. -/
structure Fields where
  length : LengthSummary := {}
  operands : Nat := 0
  named : Bool := false
  first : Integer.Interval := .singleton 1
  last : Integer.Interval := .singleton 0

def fields (s : ExpressionState) : Fields :=
  ⟨⟨s.minimumLength, s.staticLength, s.dynamicCount, s.emptyValue⟩, s.operands, s.namedSeen, s.firstIndex, s.lastIndex⟩

def Fields.state (s : Fields) : ExpressionState where
  minimumLength := s.length.minimumLength
  staticLength := s.length.staticLength
  dynamicCount := s.length.dynamicCount
  emptyValue := s.length.empty
  operands := s.operands
  namedSeen := s.named
  firstIndex := s.first
  lastIndex := s.last

def Fields.result (s : Fields) (after : Nat) : ExpressionResult :=
  {s.state.result with after}

def Fields.append (s : Fields) (elaborating : Bool) (value : ValueResult) : Fields :=
  fields (Action.operand.update elaborating s.state value)

/-- Precisely the rejection tests made after the scanner selects a leaf
instead of an opening parenthesis. Each leaf is charged its native operand count. -/
def Fields.admits (s : Fields) (elaborating : Bool) (value : ValueResult) : Prop :=
  ¬ (value.after = 0 ∨ value.operands > maxExpressionOperands - s.operands ∨
    (elaborating = true ∧ s.length.dynamicCount = 0 ∧ value.dynamicSeen = false ∧
      ((concatenatedFirst s.state value).isEmpty = true ∨ (concatenatedLast s.state value).isEmpty = true)) ∨
    value.staticLength > maxSourceLength - s.length.staticLength ∨ value.minimumLength > maxSourceLength - s.length.minimumLength)

/-- The same order, intermediate bounds and budgets as the native walk.
Appending histories preserves the boundary reached by the first one. -/
inductive Steps (elaborating : Bool) : Fields → List Piece → Fields → Prop
  | nil {s} : Steps elaborating s [] s
  | cons {s piece pieces out} : s.admits elaborating piece.value.toValueResult →
    Steps elaborating (s.append elaborating piece.value.toValueResult) pieces out →
    Steps elaborating s (piece :: pieces) out

theorem Steps.append {elaborating a middle z xs ys} (left : Steps elaborating a xs middle)
    (right : Steps elaborating middle ys z) : Steps elaborating a (xs ++ ys) z := by
  induction left with
  | nil => exact right
  | cons ok _ ih => exact .cons ok (ih right)

private theorem admitted {text elaborating s value} (chosen : choose text elaborating s value = .operand) :
    (fields s).admits elaborating value := by
  dsimp only [choose] at chosen
  repeat' split at chosen <;> try contradiction
  assumption

private theorem step_fields {text elaborating read s} (positive : (step text elaborating read s).position ≠ 0) :
    Steps elaborating (fields s.toExpressionState) (piecesAt text elaborating read s)
      (fields (step text elaborating read s).toExpressionState) := by
  cases chosen : choose text elaborating s.toExpressionState (read s.position).toValueResult with
  | invalid => exact False.elim (positive (by simp only [NativeText.step, chosen, Action.update, invalidExpressionState]))
  | operand =>
    simp only [NativeText.step, piecesAt, chosen]
    exact .cons (admitted chosen) .nil
  | unchanged | opened | join | closed | complete =>
    simp only [NativeText.step, piecesAt, chosen]
    exact .nil

/-- Reconstruct all declaration-observable fields and the unreturned operand
count from the actual trace, retaining every intermediate native admission test. -/
theorem trace_fields {text elaborating read s pieces answer} (source : Trace text elaborating read s pieces answer) :
    ∃ out, Steps elaborating (fields s.toExpressionState) pieces out ∧ out.result answer.after = answer.toExpressionResult := by
  induction source with
  | complete => exact ⟨_, .nil, rfl⟩
  | last _ _ positive _ => exact ⟨_, step_fields positive, rfl⟩
  | next _ _ positive _ _ _ ih =>
    obtain ⟨out, tail, result⟩ := ih
    exact ⟨out, (step_fields positive).append tail, result⟩

end Silver.ScalarFunctions.Initializers.StringReader
