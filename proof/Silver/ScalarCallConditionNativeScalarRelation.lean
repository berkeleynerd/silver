module

public import Silver.ScalarCallConditionNativeScalarGuard
public import Silver.ScalarCallConditionNativeResult
public import Silver.ScalarInitializerOccurrenceTables

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate
open Initializers (componentEntries integer_component_results)

/-- Each physical integer reader sees its own recursive call table. Both
tables are selected from disjoint, ordered spans of the original unit. -/
theorem scalar_pair_inference {file : OriginalFile} (caller : Caller) {p q : Nat}
    (left right : Parsed IntegerOperand) (ordered : left.after ≤ q)
    (leftSource : Facts file caller ExpressionActual.integer p left)
    (rightSource : Facts file caller ExpressionActual.integer q right)
    (bodies : Bodies) (flow : Flow) :
    let ops := expressionActualOps caller
    let both := left.value.entries ++ right.value.entries
    (left.value.term.infer (checkAt ops left.value.entries bodies) flow =
      left.value.term.infer (checkAt ops both bodies) flow) ∧
    (right.value.term.infer (checkAt ops right.value.entries bodies) flow =
      right.value.term.infer (checkAt ops both bodies) flow) := by
  let a : Initializers.Component IntegerOperand := ⟨p, left⟩
  let b : Initializers.Component IntegerOperand := ⟨q, right⟩
  have original : ∀ c ∈ [a, b], Facts file caller ExpressionActual.integer c.start c.parsed := by
    intro c member
    rcases List.mem_cons.mp member with rfl | second
    · exact leftSource
    · cases List.mem_singleton.mp second
      exact rightSource
  have spans : [a, b].Pairwise (fun x y => x.parsed.after ≤ y.start) := by
    refine .cons ?_ (.cons (by simp) .nil)
    intro item member
    cases List.mem_singleton.mp member
    exact ordered
  let state : State := ⟨Bindings.emptyValues, [], false, Integer.emptyStore, Boolean.emptyStore⟩
  have each (c) (member : c ∈ [a, b]) := (integer_component_results original spans member bodies bodies flow state).1
  constructor
  · simpa [a, b, Initializers.Component.term, componentEntries] using each a (by simp)
  · simpa [a, b, Initializers.Component.term, componentEntries] using each b (by simp)

/-- The Boolean result retains the concatenated table, while interval
checking uses the table of each individual scalar operand. -/
def scalarPair (ctx : ParseContext) (model : ActiveFlow → Flow) (bodies : Bodies) (facts : ActiveFlow)
    (op : Comparison) (left right : Parsed IntegerOperand) : Option ConditionReading := do
  let check := checkAt (expressionActualOps (callerAt ctx))
  let lo ← left.value.term.infer (check left.value.entries bodies) (model facts)
  let hi ← right.value.term.infer (check right.value.entries bodies) (model facts)
  let first := comparisonBranch ctx facts op.toInteger left.value.term right.value.term lo hi true
  let second := comparisonBranch ctx facts op.toInteger left.value.term right.value.term lo hi false
  some ⟨left.binary (.scalarCompare op.toInteger) right, first, second⟩

private theorem joint_pair {file : OriginalFile} (ctx : ParseContext) (model : ActiveFlow → Flow)
    (bodies : Bodies) (facts : ActiveFlow) (op : Comparison) {p q : Nat} (left right : Parsed IntegerOperand)
    (ordered : left.after ≤ q) (a : Facts file (callerAt ctx) ExpressionActual.integer p left)
    (b : Facts file (callerAt ctx) ExpressionActual.integer q right) :
    (do
      let parsed := left.binary (.scalarCompare op.toInteger) right
      let pair ← scalarOutcomes ctx model bodies facts parsed
      some (⟨parsed, pair.1, pair.2⟩ : ConditionReading)) = scalarPair ctx model bodies facts op left right := by
  obtain ⟨x, y⟩ := scalar_pair_inference (callerAt ctx) left right ordered a b bodies (model facts)
  simp only [scalarOutcomes, Parsed.binary, ← x, ← y, scalarPair]
  cases left.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) left.value.entries bodies) (model facts) <;>
    cases right.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) right.value.entries bodies) (model facts) <;> rfl

def localScalarComparison (ctx : ParseContext) (g : Grammar text IntegerOperand) (model : ActiveFlow → Flow)
    (bodies : Bodies) (facts : ActiveFlow) (p : Nat) : Option ConditionReading := do
  let left ← g.read p
  let (next, op) ← (comparisons text).read left.after
  let right ← g.read next
  scalarPair ctx model bodies facts op left right

theorem scalar_comparison_read {file : OriginalFile} (ctx : ParseContext)
    (operands : ActiveFlow → Grammar file.prefixBytes IntegerOperand) (model : ActiveFlow → Flow)
    (bodies : Bodies) (facts : ActiveFlow) {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (source : (operands facts).Original (callerAt ctx) ExpressionActual.integer) :
    (reachedScalar ctx operands model bodies).read facts p =
      localScalarComparison ctx (operands facts) model bodies facts p := by
  simp only [reachedScalar, checkedRelations, relations, localScalarComparison, integerRelation]
  cases a : (operands facts).read p with
  | none => rfl
  | some left =>
    simp only [Bind.bind, Option.bind]
    have l := ((operands facts).recognizes bound).mp a
    have leftBound := (operands facts).bounds bound l
    cases b : (comparisons file.prefixBytes).read left.after with
    | none => rfl
    | some token =>
      obtain ⟨q, op⟩ := token
      simp only [Option.map]
      have step := (comparisons file.prefixBytes).bounds leftBound.2 (((comparisons file.prefixBytes).recognizes leftBound.2).mp b)
      cases c : (operands facts).read q with
      | none => rfl
      | some right =>
        have r := ((operands facts).recognizes step.2).mp c
        exact joint_pair ctx model bodies facts op left right (Nat.le_of_lt step.1) (source start bound l)
          (source (by omega) step.2 r)

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
