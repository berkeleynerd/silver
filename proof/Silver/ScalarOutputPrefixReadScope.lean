module

public import Silver.ScalarOutputPrefixAssignments

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Scope
open Predicate Initializers

/-- Slots below the input-table lengths hold named scalar objects. Array
descriptors use separate ranges above each scalar store's capacity. -/
structure Agreement (ctx : ParseContext) (left right : State) : Prop where
  values : left.values = right.values
  input : left.input = right.input
  valid : left.inputValid = right.inputValid
  ints : ∀ i, i ≤ ctx.scalarNames.length ∨ ArrayBindings.scalarLimit < i → left.integers i = right.integers i
  flags : ∀ i, i ≤ ctx.booleanNames.length ∨ BooleanBindings.maxBindings < i → left.booleans i = right.booleans i

def integer (ctx : ParseContext) : IntegerOperand → Prop
  | .existing (.literal _) | .call _ => True
  | .existing (.name slot) => slot ≤ ctx.scalarNames.length
  | .existing _ => False
  | .indexed array index => ArrayBindings.scalarLimit < array.base ∧ integer ctx index
  | .unary _ a => integer ctx a
  | .binary _ a b => integer ctx a ∧ integer ctx b

def flag (ctx : ParseContext) : BooleanOperand → Prop
  | .existing (.booleanLiteral _) | .existing .inputValid | .existing (.lengthCompare ..) | .call _ => True
  | .existing (.booleanName slot) => slot ≤ ctx.booleanNames.length
  | .existing _ => False
  | .indexed array index => BooleanBindings.maxBindings < array.base ∧ integer ctx index
  | .scalarCompare _ a b => integer ctx a ∧ integer ctx b
  | .textCompare _ => False
  | .grouped t | .negated t => flag ctx t
  | .shortCircuit _ a b | .eager _ a b => flag ctx a ∧ flag ctx b

def actual (ctx : ParseContext) : ExpressionActual → Prop
  | .integer t => integer ctx t
  | .boolean t => flag ctx t
  | .array _ array => ArrayBindings.scalarLimit < array.base

def Entries (ctx : ParseContext) (entries : List (Entry ExpressionActual)) : Prop :=
  ∀ entry ∈ entries, ∀ a ∈ entry.written, actual ctx a.2.value

def Input (ctx : ParseContext) (v : ReadExpression) : Prop := actual ctx v.term ∧ Entries ctx v.nested

section
variable {ctx : ParseContext} {left right : State} (same : Agreement ctx left right)
  {first second : Evaluator} (calls : ∀ key, first left key = second right key)
include same calls

theorem integer_agrees (t : IntegerOperand) (read : integer ctx t) :
    t.evaluate first left = t.evaluate second right := by
  induction t with
  | existing e =>
    cases e with
    | literal => rfl
    | name i => exact congrArg Integer.checkedValue (same.ints i (Or.inl read))
    | _ => contradiction
  | call key => simp only [IntegerOperand.evaluate, calls]
  | indexed array i ih =>
    have cell (index : Int) : array.project left.integers index = array.project right.integers index := by
      apply same.ints
      right
      have high := read.1
      unfold Integer.ArrayDescriptor.address
      omega
    simp only [IntegerOperand.evaluate, ih read.2, cell]
  | unary op a ih => simp only [IntegerOperand.evaluate, ih read]
  | binary op a b ha hb => simp only [IntegerOperand.evaluate, ha read.1, hb read.2]

theorem flag_agrees (t : BooleanOperand) (read : flag ctx t) :
    t.evaluate first left = t.evaluate second right := by
  induction t with
  | existing e =>
    cases e with
    | booleanLiteral => rfl
    | booleanName i => exact congrArg some (same.flags i (Or.inl read))
    | inputValid => exact congrArg some same.valid
    | lengthCompare => simp only [BooleanOperand.evaluate, Condition.checkedEvaluate, same.values]
    | _ => contradiction
  | call key => simp only [BooleanOperand.evaluate, calls]
  | indexed array i =>
    have cell (index : Int) : array.project left.booleans index = array.project right.booleans index := by
      apply same.flags
      right
      have high := read.1
      change BooleanBindings.maxBindings < array.base + _
      omega
    simp only [BooleanOperand.evaluate, integer_agrees same calls i read.2, cell]
  | scalarCompare _ a b => simp only [BooleanOperand.evaluate, integer_agrees same calls a read.1, integer_agrees same calls b read.2]
  | textCompare => contradiction
  | grouped _ ih | negated _ ih => simp only [BooleanOperand.evaluate, ih read]
  | shortCircuit _ _ _ ha hb | eager _ _ _ ha hb => simp only [BooleanOperand.evaluate, ha read.1, hb read.2]

theorem actual_agrees (t : ExpressionActual) (read : actual ctx t) :
    t.evaluate first left = t.evaluate second right := by
  cases t with
  | integer e => exact congrArg (Option.map ScalarFunctions.Value.integer) (integer_agrees same calls e read)
  | boolean e => exact congrArg (Option.map ScalarFunctions.Value.boolean) (flag_agrees same calls e read)
  | array id array =>
    apply congrArg (fun a => some (ScalarFunctions.Value.array a))
    apply NamedArrayParameters.capture_congr
    intro i inside
    apply same.ints i (Or.inr (Nat.lt_of_lt_of_le read inside.1))

end

private theorem inputs_congr {f g : α → Option ScalarFunctions.Value} (items : List α)
    (same : ∀ item ∈ items, f item = g item) : evaluateInputs f items = evaluateInputs g items := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp only [evaluateInputs, same head List.mem_cons_self,
      ih (fun item member => same item (List.mem_cons_of_mem _ member))]

/-- Resolve every physical occurrence at its own finite fuel and evaluate all
its original written actuals before applying the earlier independent body. -/
theorem row_agrees {ctx : ParseContext} {left right : State} (same : Agreement ctx left right)
    {bodies : Bodies} (independent : ∀ id b, bodies id = some b → ExpressionFunctions.CallerIndependent b)
    (v : ReadExpression) (read : Input ctx v) :
    let ops := expressionActualOps (callerAt ctx)
    v.term.evaluate (evaluateAt ops v.nested bodies) left = v.term.evaluate (evaluateAt ops v.nested bodies) right := by
  let ops := expressionActualOps (callerAt ctx)
  have agree (n : Nat) (key : Key) : Occurrence.evaluate ops v.nested bodies n left key =
      Occurrence.evaluate ops v.nested bodies n right key := by
    induction n generalizing key with
    | zero => rfl
    | succ n ih =>
      simp only [Occurrence.evaluate]
      cases found : resolve v.nested bodies key with
      | none => rfl
      | some r =>
        obtain ⟨entry, hit, body, perm, _⟩ := resolve_source found
        have args :
            evaluateInputs (fun a => ops.evaluate (withinActual key a.2
              (Occurrence.evaluate ops v.nested bodies n)) left a.2.value) r.arguments =
            evaluateInputs (fun a => ops.evaluate (withinActual key a.2
              (Occurrence.evaluate ops v.nested bodies n)) right a.2.value) r.arguments := by
          apply inputs_congr
          intro a ha
          apply actual_agrees same
          · intro child
            unfold withinActual
            split
            · exact ih child
            · rfl
          · exact read.2 entry (lookup_mem hit) a (perm.mem_iff.mpr ha)
        simp only [Option.bind_some]
        rw [args]
        cases evaluateInputs _ r.arguments with
        | none => rfl
        | some values =>
          simp only [Option.bind_some]
          split
          · rw [independent key.callee r.body body left right values]
          · rfl
  exact actual_agrees same (fun key => agree (key.site.width + 1) key) _ read.1

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Scope
