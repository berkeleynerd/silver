module

public import Silver.ScalarArrayGrammar
public import Silver.ScalarPrecedenceGroups

@[expose] public section

/-! Checked results for the ordinary Integer grammar. The interval environment
can describe a scalar scope, array metadata, or a table of named array views.
Every operator inspects the bounds and operand count of its immediate children. -/
namespace Silver.ScalarExpression.Native

def ValidText (text : Source) : Prop := 0 < text.length ∧ text.length ≤ 4096

def ResultType (value : Result) : Prop :=
  value.after ≤ 4097 ∧ value.bounds.Bounded ∧ value.operands ≤ maxOperands

def literalResult (number : ScalarLiteral.Result) (negative : Bool) : Result :=
  let checked := Integer.checked (Integer.Interval.singleton (signedValue number.value negative))
  if number.after = 0 ∨ checked.safe = false then invalid
  else ⟨number.after, checked.bounds, 1, true⟩

def unaryResult (operand : Result) (negative : Bool) : Result :=
  let checked := if negative then Integer.checkedNegate operand.bounds else ⟨true, operand.bounds⟩
  if operand.after = 0 ∨ checked.safe = false then invalid
  else {operand with bounds := checked.bounds}

def binaryResult (left right : Result) (operator : Nat) : Result :=
  let checked := if operator = 43 then Integer.checkedAdd left.bounds right.bounds
    else if operator = 45 then Integer.checkedSubtract left.bounds right.bounds
    else if operator = 42 then Integer.checkedMultiply left.bounds right.bounds
    else if operator = 47 then Integer.checkedDivide left.bounds right.bounds
    else if operator = 109 then Integer.checkedModulo left.bounds right.bounds
    else if operator = 114 then Integer.checkedRemainder left.bounds right.bounds
    else ⟨false, Integer.Interval.empty⟩
  if left.after = 0 ∨ right.after = 0 ∨ checked.safe = false ∨ left.operands > maxOperands - right.operands
  then invalid else ⟨right.after, checked.bounds, left.operands + right.operands, left.isStatic && right.isStatic⟩

def closeResult (text : Source) (value : Result) : Result :=
  let after := symbol text value.after 41
  if after = 0 then invalid else {value with after := after}

def unaryOperatorResult (operand : Result) (operator : Nat) : Result :=
  let checked := if operator = 43 then ⟨true, operand.bounds⟩
    else if operator = 45 then Integer.checkedNegate operand.bounds
    else if operator = 97 then Integer.checkedAbsolute operand.bounds
    else ⟨false, Integer.Interval.empty⟩
  if operand.after = 0 ∨ checked.safe = false then invalid else {operand with bounds := checked.bounds}

def summarizeIn (names : Environment) (boundsAt : Integer.Ranges) (parsed : Option Parsed) : Result :=
  match parsed with
  | none => invalid
  | some value =>
    if value.after = 0 ∨ maxOperands < leaves value.expression then invalid
    else match value.expression.infer boundsAt with
      | none => invalid
      | some bounds => ⟨value.after, bounds, leaves value.expression, isStatic names value.expression⟩

theorem scalar_summary (names : Environment) (parsed : Option Parsed) :
    summarize names parsed = summarizeIn names (ranges names) parsed := by cases parsed <;> rfl

theorem metadata_summary (names : Environment) (arrays : ArrayBindings.Metadata)
    (initials : ArrayBindings.Initials) (elaborating : Bool) (parsed : Option Parsed) :
    summarizeArrays names arrays initials elaborating parsed =
      summarizeIn names (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) parsed := by
  cases parsed <;> rfl

theorem table_summary (names : Environment) (arrays : ArrayBindings.Table)
    (initials : ArrayBindings.Initials) (elaborating : Bool) (parsed : Option Parsed) :
    ArrayGrammar.summarize names arrays initials elaborating parsed =
      summarizeIn names (ArrayBindings.viewRanges arrays.items initials elaborating (ranges names)) parsed := by
  cases parsed <;> rfl

variable (boundsAt : Integer.Ranges)

theorem literal_result_summary (names : Environment) (number : ScalarLiteral.Result) (negative : Bool) :
    literalResult number negative = summarizeIn names boundsAt (literal number negative) := by
  unfold literalResult literal
  dsimp only
  by_cases zero : number.after = 0
  · simp [zero, summarizeIn]
  · simp only [zero, false_or, ↓reduceIte, summarizeIn, leaves, maxOperands,
      show ¬ 64 < 1 by decide, or_self, Integer.Expr.infer, Integer.accepted, isStatic]
    cases checked : (Integer.checked (Integer.Interval.singleton (signedValue number.value negative))).safe <;>
      simp

theorem sign_result_summary (names : Environment) (parsed : Option Parsed) (negative : Bool) :
    unaryResult (summarizeIn names boundsAt parsed) negative =
      summarizeIn names boundsAt (parsed.map fun value => unary value negative) := by
  cases parsed with
  | none => simp [summarizeIn, unaryResult, invalid]
  | some value =>
      by_cases zero : value.after = 0
      · cases negative <;> simp [summarizeIn, zero, unary, unaryResult, invalid]
      · by_cases tooMany : maxOperands < leaves value.expression
        · cases negative <;> simp [summarizeIn, unary, leaves, tooMany, unaryResult, invalid]
        · cases inferred : value.expression.infer boundsAt with
          | none =>
              cases negative <;> simp [summarizeIn, unary, leaves, zero, tooMany,
                Integer.Expr.infer, inferred, unaryResult, invalid]
          | some bounds =>
              cases negative
              · simp [summarizeIn, unary, leaves, zero, tooMany, Integer.Expr.infer,
                  inferred, isStatic, unaryResult]
              · cases checked : (Integer.checkedNegate bounds).safe <;>
                  simp [summarizeIn, unary, leaves, zero, tooMany, Integer.Expr.infer,
                    inferred, isStatic, unaryResult, Integer.accepted, checked]

theorem binary_result_summary (names : Environment) (left right : Parsed) (operator : Nat)
    (leftPositive : left.after ≠ 0) (rightPositive : right.after ≠ 0) :
    binaryResult (summarizeIn names boundsAt (some left)) (summarizeIn names boundsAt (some right)) operator =
      summarizeIn names boundsAt (binary left right operator) := by
  by_cases unsupported : operator ≠ 43 ∧ operator ≠ 45 ∧ operator ≠ 42 ∧
      operator ≠ 47 ∧ operator ≠ 109 ∧ operator ≠ 114
  · simp [binaryResult, binary, unsupported.1, unsupported.2.1, unsupported.2.2.1,
      unsupported.2.2.2.1, unsupported.2.2.2.2.1, unsupported.2.2.2.2.2, summarizeIn]
  · have supported : operator = 43 ∨ operator = 45 ∨ operator = 42 ∨
        operator = 47 ∨ operator = 109 ∨ operator = 114 := by omega
    rcases supported with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [binaryResult, binary, Nat.reduceEqDiff, ↓reduceIte, summarizeIn, leaves,
        Integer.Expr.infer, isStatic]
    all_goals
      have leftLeaves := leaves_positive left.expression
      have rightLeaves := leaves_positive right.expression
      by_cases leftLarge : maxOperands < leaves left.expression
      · have totalLarge : maxOperands < leaves left.expression + leaves right.expression := by omega
        simp [leftLarge, totalLarge, invalid]
      · by_cases rightLarge : maxOperands < leaves right.expression
        · have totalLarge : maxOperands < leaves left.expression + leaves right.expression := by omega
          simp [rightLarge, totalLarge, invalid]
        · simp only [leftPositive, rightPositive, leftLarge, rightLarge, false_or, ↓reduceIte]
          cases leftInferred : left.expression.infer boundsAt with
          | none => simp [invalid]
          | some leftBounds =>
              cases rightInferred : right.expression.infer boundsAt with
              | none => simp [invalid]
              | some rightBounds =>
                  simp only [leftPositive, rightPositive, false_or, Option.bind_some, Integer.accepted]
                  have resource : (leaves left.expression > maxOperands - leaves right.expression) =
                      (maxOperands < leaves left.expression + leaves right.expression) := by
                    apply propext
                    omega
                  simp only [resource]
                  first
                  | cases checked : (Integer.checkedAdd leftBounds rightBounds).safe <;>
                      simp <;> split <;> rfl
                  | cases checked : (Integer.checkedSubtract leftBounds rightBounds).safe <;>
                      simp <;> split <;> rfl
                  | cases checked : (Integer.checkedMultiply leftBounds rightBounds).safe <;>
                      simp <;> split <;> rfl
                  | cases checked : (Integer.checkedDivide leftBounds rightBounds).safe <;>
                      simp <;> split <;> rfl
                  | cases checked : (Integer.checkedModulo leftBounds rightBounds).safe <;>
                      simp <;> split <;> rfl
                  | cases checked : (Integer.checkedRemainder leftBounds rightBounds).safe <;>
                      simp <;> split <;> rfl

theorem unary_operator_sign (operand : Result) (negative : Bool) :
    unaryOperatorResult operand (if negative then 45 else 43) = unaryResult operand negative := by
  cases negative <;> rfl

theorem absolute_result_summary (names : Environment) (parsed : Option Parsed) :
    unaryOperatorResult (summarizeIn names boundsAt parsed) 97 =
      summarizeIn names boundsAt (parsed.map fun value => {value with expression := .absolute value.expression}) := by
  cases parsed with
  | none => rfl
  | some value =>
    by_cases rejected : value.after = 0 ∨ maxOperands < leaves value.expression
    · simp [summarizeIn, leaves, rejected, unaryOperatorResult, invalid]
    · have positive : value.after ≠ 0 := fun zero => rejected (Or.inl zero)
      cases inferred : value.expression.infer boundsAt with
      | none => simp [summarizeIn, leaves, rejected, Integer.Expr.infer, inferred, unaryOperatorResult, invalid]
      | some bounds =>
        have fits : ¬ maxOperands < leaves value.expression := fun large => rejected (Or.inr large)
        cases checked : (Integer.checkedAbsolute bounds).safe <;>
          simp [summarizeIn, leaves, positive, fits, Integer.Expr.infer, inferred, unaryOperatorResult,
            isStatic, Integer.accepted, checked]

theorem unary_operator_invalid (operand : Result) {operator : Nat}
    (other : operator ≠ 43 ∧ operator ≠ 45 ∧ operator ≠ 97) :
    unaryOperatorResult operand operator = invalid := by
  simp [unaryOperatorResult, other.1, other.2.1, other.2.2]

theorem summary_cursor (names : Environment) (value : Parsed) :
    summarizeIn names boundsAt (some value) = invalid ∨
      ((summarizeIn names boundsAt (some value)).after = value.after ∧ value.after ≠ 0) := by
  simp only [summarizeIn]
  split
  · exact Or.inl rfl
  · rename_i good
    cases value.expression.infer boundsAt with
    | none => exact Or.inl rfl
    | some _ => exact Or.inr ⟨rfl, fun zero => good (Or.inl zero)⟩

theorem binary_result_after (left right : Result) (operator : Nat) :
    (binaryResult left right operator).after = 0 ∨ (binaryResult left right operator).after = right.after := by
  unfold binaryResult
  dsimp only
  generalize checked : (if operator = 43 then Integer.checkedAdd left.bounds right.bounds
      else if operator = 45 then Integer.checkedSubtract left.bounds right.bounds
      else if operator = 42 then Integer.checkedMultiply left.bounds right.bounds
    else if operator = 47 then Integer.checkedDivide left.bounds right.bounds
    else if operator = 109 then Integer.checkedModulo left.bounds right.bounds
    else if operator = 114 then Integer.checkedRemainder left.bounds right.bounds
      else ⟨false, Integer.Interval.empty⟩) = result
  split <;> simp [invalid]

theorem binary_invalid_left (right : Result) (operator : Nat) :
    binaryResult invalid right operator = invalid := by simp [binaryResult, invalid]

theorem binary_invalid_right (left : Result) (operator : Nat) :
    binaryResult left invalid operator = invalid := by simp [binaryResult, invalid]

theorem close_invalid (text : Source) : closeResult text invalid = invalid := rfl

theorem close_group_summary (text : Source) (names : Environment) (parsed : Option Parsed) :
    closeResult text (summarizeIn names boundsAt parsed) = summarizeIn names boundsAt (do
      let value ← parsed
      let closed := symbol text value.after 41
      if closed = 0 then none else some ⟨closed, .parenthesized value.expression⟩) := by
  cases parsed with
  | none => rfl
  | some value =>
    change closeResult text (summarizeIn names boundsAt (some value)) = summarizeIn names boundsAt
      (if symbol text value.after 41 = 0 then none
       else some ⟨symbol text value.after 41, .parenthesized value.expression⟩)
    by_cases zero : value.after = 0
    · simp [zero, summarizeIn, symbol, skip, close_invalid]
    by_cases closed : symbol text value.after 41 = 0
    · simp only [closed, ↓reduceIte, summarizeIn, zero, false_or]
      split
      · rfl
      · cases value.expression.infer boundsAt with
        | none => rfl
        | some _ => simp [closeResult, closed]
    · simp only [closed, ↓reduceIte, summarizeIn, zero, false_or, leaves, Integer.Expr.infer, isStatic]
      split
      · rfl
      · cases value.expression.infer boundsAt with
        | none => rfl
        | some _ => simp [closeResult, closed]

end Silver.ScalarExpression.Native
