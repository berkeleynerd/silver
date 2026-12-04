module

public import Silver.ScalarCallIntegerFullExpression
public import Silver.ScalarOutputIntegerGroups

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Compose Predicate ScalarExpression ScalarExpression.Native ScalarReadEffects

def closeParsed (text : Source) (parsed : Option (Parsed IntegerOperand)) : Option (Parsed IntegerOperand) := do
  let value ← parsed
  let closed := symbol text value.after 41
  if closed = 0 then none else some (value.unary (IntegerOperand.unary .grouped) closed)

theorem unary_cursor (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (v : Parsed IntegerOperand) {closed : Nat} (before : v.after ≠ 0) (after : closed ≠ 0) :
    integerResult origin bodies flow (some (v.unary (IntegerOperand.unary .grouped) closed)) =
      let result := integerResult origin bodies flow (some v)
      if result.after = 0 then fullInvalid else {result with after := closed} := by
  simp only [integerResult, Parsed.unary, before, after, false_or,
    IntegerOperand.readCount, IntegerOperand.infer,
    IntegerOperand.sourceStatic]
  split
  · rfl
  · cases inferred : v.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow with
    | none => rfl
    | some bounds =>
      simp only [Option.bind_some, UnaryOperator.infer, before, ↓reduceIte]
      rfl

/-- Closing a group retains the full value and effect mask, while rejection
of its child cannot be repaired by a closing delimiter. -/
theorem close_projection (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (text : Source) (parsed : Option (Parsed IntegerOperand))
    (positive : ∀ v, parsed = some v → v.after ≠ 0) :
    fullCloseResult text (integerResult origin bodies flow parsed) =
      integerResult origin bodies flow (closeParsed text parsed) := by
  cases parsed with
  | none => simp [integerResult, closeParsed, fullCloseResult, closeResult, fullInvalid, invalid, symbol, skip]
  | some v =>
    have before := positive v rfl
    change fullCloseResult text (integerResult origin bodies flow (some v)) =
      integerResult origin bodies flow
        (if symbol text v.after 41 = 0 then none
         else some (v.unary (IntegerOperand.unary .grouped) (symbol text v.after 41)))
    by_cases closed : symbol text v.after 41 = 0
    · simp only [closed, ↓reduceIte]
      change fullCloseResult text (integerResult origin bodies flow (some v)) = fullInvalid
      obtain failed | same := result_cursor origin bodies flow v
      · rw [failed]
        simp [fullCloseResult, closeResult, fullInvalid, invalid, symbol, skip]
      · simp only [fullCloseResult, closeResult, same, closed, ↓reduceIte]
        rfl
    · simp only [closed, ↓reduceIte]
      rw [unary_cursor origin bodies flow v before closed]
      obtain failed | same := result_cursor origin bodies flow v
      · rw [failed]
        simp [fullCloseResult, closeResult, fullInvalid, invalid, symbol, skip]
      · simp only [fullCloseResult, closeResult, same, closed, before, ↓reduceIte]


theorem close_original {file : OriginalFile} {origin : ReadEffects.Context} {p : Nat}
    {v closed : Parsed IntegerOperand}
    (source : Facts file (callerAt origin.names) ExpressionActual.integer p v)
    (bounded : v.after ≤ file.prefixBytes.length + 1)
    (found : closeParsed file.prefixBytes (some v) = some closed) :
    Facts file (callerAt origin.names) ExpressionActual.integer p closed ∧
      v.after < closed.after ∧ closed.after ≤ file.prefixBytes.length + 1 := by
  change (if symbol file.prefixBytes v.after 41 = 0 then none else
    some (v.unary (IntegerOperand.unary .grouped) (symbol file.prefixBytes v.after 41))) = some closed at found
  split at found
  · contradiction
  · rename_i present
    cases found
    have extent := symbol_bounds bounded present
    exact ⟨unary_facts source (Nat.le_refl _) (Nat.le_of_lt extent.1)
      (fun _ => trivial) (fun _ h => h), extent⟩

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
