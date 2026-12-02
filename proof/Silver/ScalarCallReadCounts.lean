module

public import Silver.ScalarCallMixedExecution
public import Silver.ScalarCallReadEffects
public import Silver.ScalarExpressionFullResult

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open ScalarReadEffects

/-- Calls contribute one operand in their containing expression. Their own
actuals are read independently. An array element adds its subscript's count. -/
def IntegerOperand.readCount : IntegerOperand → Nat
  | .existing expr => ScalarExpression.leaves expr
  | .call _ => 1
  | .indexed _ index => index.readCount + 1
  | .unary _ arg => arg.readCount
  | .binary _ left right => left.readCount + right.readCount

def IntegerOperand.sourceStatic (names : ScalarExpression.Environment) : IntegerOperand → Bool
  | .existing expr => ScalarExpression.isStatic names expr
  | .call _ | .indexed _ _ => false
  | .unary _ arg => arg.sourceStatic names
  | .binary _ left right => left.sourceStatic names && right.sourceStatic names

theorem IntegerOperand.readCount_positive (value : IntegerOperand) : 0 < value.readCount := by
  induction value with
  | existing e => induction e <;> simp_all [readCount, ScalarExpression.leaves] <;> omega
  | call => exact Nat.zero_lt_succ _
  | indexed => exact Nat.zero_lt_succ _
  | unary _ _ ih => exact ih
  | binary _ _ _ l r => change 0 < _ + _; omega

namespace Mixed

/-- A Boolean component reserves one operand for the indexed read itself.
An independent Integer expression starts with the full operand budget. -/
def countedInteger {text : Source} (g : Grammar text IntegerOperand) (reserved : Nat := 0) :
    Grammar text IntegerOperand where
  read := fun p => do
    let v ← g.read p
    if v.value.term.readCount + reserved ≤ ScalarExpression.maxOperands then some v else none
  At := fun p v => g.At p v ∧ v.value.term.readCount + reserved ≤ ScalarExpression.maxOperands
  recognizes := by
    intro p v b
    constructor
    · intro found
      obtain ⟨a, read, checked⟩ := Option.bind_eq_some_iff.mp found
      split at checked
      · cases checked; exact ⟨(g.recognizes b).mp read, by assumption⟩
      · contradiction
    · rintro ⟨original, count⟩
      exact Option.bind_eq_some_iff.mpr ⟨_, (g.recognizes b).mpr original, ite_eq_left count⟩
  bounds := fun bound source => g.bounds bound source.1

theorem countedInteger_original {file : OriginalFile} {caller} {g : Grammar file.prefixBytes IntegerOperand}
    (source : g.Original caller ExpressionActual.integer) (reserved : Nat := 0) :
    (countedInteger g reserved).Original caller ExpressionActual.integer :=
  fun start bound read => source start bound read.1

theorem countedInteger_include {text : Source} {a b : Grammar text IntegerOperand} {lower}
    (children : a.IncludesFrom b lower) (reserved : Nat := 0) :
    (countedInteger a reserved).IncludesFrom (countedInteger b reserved) lower :=
  fun start bound read => ⟨children start bound read.1, read.2⟩

open ScalarExpression.Native

/-- The occurrence table comes from this same parsed operand, including every
nested actual, so its read mask uses the caller's selected watch. -/
def integerResult (ctx : ReadEffects.Context) (bodies : Bodies) (flow : Predicate.Flow) : Option (Parsed IntegerOperand) → FullResult
  | none => fullInvalid
  | some p =>
      if p.after = 0 ∨ p.value.term.readCount > ScalarExpression.maxOperands then fullInvalid else
        match p.value.term.infer (checkAt (expressionActualOps (callerAt ctx.names)) p.value.entries bodies) flow with
        | none => fullInvalid
        | some bounds => ⟨⟨p.after, bounds, p.value.term.readCount, p.value.term.sourceStatic ctx.names.scalarNames⟩,
            ReadEffects.complete ctx (.integer p.value.term) p.value.entries⟩

theorem integerResult_watch (ctx : ReadEffects.Context) (watch : WatchedObject) (bodies flow parsed) :
    (integerResult {ctx with watch := watch} bodies flow parsed).toResult = (integerResult ctx bodies flow parsed).toResult := by
  cases parsed with
  | none => rfl
  | some p =>
    by_cases rejected : p.after = 0 ∨ p.value.term.readCount > ScalarExpression.maxOperands
    · simp only [integerResult, rejected, ↓reduceIte]
    · cases read : p.value.term.infer (checkAt (expressionActualOps (callerAt ctx.names)) p.value.entries bodies) flow <;>
        simp only [integerResult, rejected, ↓reduceIte, read]

theorem integerResult_read (ctx : ReadEffects.Context) (bodies flow) (p : Parsed IntegerOperand) (bounds : Integer.Interval)
    (after : p.after ≠ 0) (count : p.value.term.readCount ≤ ScalarExpression.maxOperands)
    (inferred : p.value.term.infer (checkAt (expressionActualOps (callerAt ctx.names)) p.value.entries bodies) flow = some bounds) :
    integerResult ctx bodies flow (some p) = ⟨⟨p.after, bounds, p.value.term.readCount, p.value.term.sourceStatic ctx.names.scalarNames⟩,
      ReadEffects.complete ctx (.integer p.value.term) p.value.entries⟩ := by
  simp [integerResult, after, Nat.not_lt.mpr count, inferred]

private theorem union_pair (a b c d : ReadEffect) :
    unionReads (unionReads a b) (unionReads c d) = unionReads (unionReads a c) (unionReads b d) := by
  rw [unionReads_assoc, ← unionReads_assoc b c d, unionReads_comm b c, unionReads_assoc c b d, ← unionReads_assoc]

/-- The read result of an operator can be folded locally and is equal to
collecting once over the complete table assembled from both original spans. -/
theorem binary_complete (ctx : ReadEffects.Context) (op : BinaryOperator) (left right : Parsed IntegerOperand) :
    ReadEffects.complete ctx (.integer (left.binary (IntegerOperand.binary op) right).value.term) (left.binary (IntegerOperand.binary op) right).value.entries =
      unionReads (ReadEffects.complete ctx (.integer left.value.term) left.value.entries)
        (ReadEffects.complete ctx (.integer right.value.term) right.value.entries) := by
  simp only [Parsed.binary, ReadEffects.complete, ReadEffects.actual, ReadEffects.integer, List.map_append, collectReads_append]
  exact union_pair ..

end Mixed
end Silver.ScalarFunctions.Occurrence
