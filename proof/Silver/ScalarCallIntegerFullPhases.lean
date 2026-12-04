module

public import Silver.ScalarCallIntegerFullTail
public import Silver.ScalarCallMixedSigned

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Compose Predicate ScalarExpression ScalarExpression.Native
open ScalarExpression.Precedence (Level)

variable (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)

theorem unary_option (op : UnaryOperator) (v : Option (Parsed IntegerOperand)) :
    fullUnaryResult (integerResult origin bodies flow v) (unaryCode op) =
      integerResult origin bodies flow (v.map (fun v => v.unary (IntegerOperand.unary op) v.after)) := by
  cases v with
  | none => simp [integerResult, fullUnaryResult, unaryOperatorResult, fullInvalid, invalid]
  | some v => exact unary_projection origin bodies flow op v

theorem factor_projection {text : Source} (primary : Grammar text IntegerOperand) (p : Nat) :
    OutputReader.factor text (fun q => integerResult origin bodies flow (primary.read q)) p =
      integerResult origin bodies flow ((factors primary).read p) := by
  unfold OutputReader.factor factors
  dsimp only
  split
  · rfl
  · exact unary_option origin bodies flow .absolute _

variable {file : OriginalFile}

theorem tail_zero (text : Source) (level : Level) (right : Nat → FullResult)
    (value : FullResult) (zero : value.after = 0) :
    OutputReader.tail text level right value = fullInvalid := by
  rw [OutputReader.tail]
  simp [OutputReader.fold, zero, fullInvalid, invalid]

theorem tail_bind {level : Level} (operand : Grammar file.prefixBytes IntegerOperand)
    (original : operand.Original (callerAt origin.names) ExpressionActual.integer)
    {p : Nat} (started : file.first ≤ p) (head : Option (Parsed IntegerOperand))
    (extent : ∀ v, head = some v → p < v.after ∧ v.after ≤ file.prefixBytes.length + 1)
    (source : ∀ v, head = some v → Facts file (callerAt origin.names) ExpressionActual.integer p v) :
    (let value := integerResult origin bodies flow head
     if value.after = 0 then fullInvalid
     else OutputReader.tail file.prefixBytes level (fun q => integerResult origin bodies flow (operand.read q)) value) =
      integerResult origin bodies flow (head.bind (readTail (integerOperators file.prefixBytes level) operand IntegerOperand.binary)) := by
  dsimp only
  have absorb (value : FullResult) :
      (if value.after = 0 then fullInvalid else OutputReader.tail file.prefixBytes level
        (fun q => integerResult origin bodies flow (operand.read q)) value) =
        OutputReader.tail file.prefixBytes level (fun q => integerResult origin bodies flow (operand.read q)) value := by
    split
    · exact (tail_zero _ _ _ value (by assumption)).symm
    · rfl
  rw [absorb]
  cases head with
  | none => exact tail_invalid ..
  | some value =>
    exact tail_projection origin bodies flow operand original value started (extent value rfl).1
      (extent value rfl).2 (source value rfl)

theorem term_projection (primary : Grammar file.prefixBytes IntegerOperand)
    (original : primary.Original (callerAt origin.names) ExpressionActual.integer)
    {p : Nat} (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) :
    OutputReader.term file.prefixBytes (fun q => integerResult origin bodies flow (primary.read q)) p =
      integerResult origin bodies flow ((terms primary).read p) := by
  have factorsEq : OutputReader.factor file.prefixBytes (fun q => integerResult origin bodies flow (primary.read q)) =
      fun q => integerResult origin bodies flow ((factors primary).read q) :=
    funext (factor_projection origin bodies flow primary)
  unfold OutputReader.term terms chain
  rw [factorsEq]
  apply tail_bind origin bodies flow (factors primary) (factors_original original) started
  · intro v read
    exact (factors primary).bounds bounded (((factors primary).recognizes bounded).mp read)
  · intro v read
    exact factors_original original started bounded (((factors primary).recognizes bounded).mp read)

/-- Only callbacks reached inside the same original unit are needed. -/
theorem tail_right_congr {text : Source} {right other : Nat → FullResult} {lower : Nat}
    (agree : ∀ p, lower ≤ p → p ≤ text.length + 1 → right p = other p)
    (rightBound : ∀ p, p ≤ text.length + 1 → (right p).after ≤ text.length + 1)
    (level : Level) (value : FullResult) (start : lower ≤ value.after)
    (bounded : value.after ≤ text.length + 1) :
    OutputReader.tail text level right value = OutputReader.tail text level other value := by
  have same : OutputReader.fold text level right value = OutputReader.fold text level other value := by
    simp only [OutputReader.fold, ScalarExpression.Precedence.levelTokenEnd_eq]
    split
    · rfl
    · split
      · rfl
      · rename_i present
        have token := binaryToken_bounds (ScalarExpression.Precedence.operatorAfter_sound present).terminal
        have trivia := skip_bounds text value.after bounded
        rw [agree _ (by omega) token.2.2]
  have next := foldStep_bound (text := text) (level := level)
    (right := fun p => (right p).toResult) rightBound (value := value.toResult) bounded
  rw [← OutputReader.fold_projection, same] at next
  conv => lhs; rw [OutputReader.tail]
  conv => rhs; rw [OutputReader.tail]
  rw [same]
  split
  · rfl
  · rename_i later
    split
    · rename_i progress
      exact tail_right_congr agree rightBound level _ (by omega) next
    · rfl
termination_by text.length + 1 - value.after
decreasing_by assumption

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
