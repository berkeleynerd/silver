module

public import Silver.ScalarCallOccurrenceOperands

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Integer

inductive UnaryOperator | positive | negative | absolute | grouped
inductive BinaryOperator | add | subtract | multiply | divide | modulo | remainder

def UnaryOperator.infer : UnaryOperator → Interval → Option Interval
  | .positive, b | .grouped, b => some b
  | .negative, b => accepted (checkedNegate b)
  | .absolute, b => accepted (checkedAbsolute b)

def UnaryOperator.run : UnaryOperator → Int → Option Int
  | .positive, x | .grouped, x => some x
  | .negative, x => checkedValue (-x)
  | .absolute, x => checkedValue (magnitude x)

theorem UnaryOperator.sound {op : UnaryOperator} {input output : Interval} {value : Int}
    (found : op.infer input = some output) (inside : input.Contains value) :
    ∃ result, op.run value = some result ∧ output.Contains result := by
  cases op with
  | positive | grouped => cases found; exact ⟨value, rfl, inside⟩
  | negative =>
    have accepted := (accepted_iff _ _).mp found
    have safe := checkedNegate_sound accepted.1 inside
    exact ⟨_, by simp [run, checkedValue, safe.2], accepted.2 ▸ safe.1⟩
  | absolute =>
    have accepted := (accepted_iff _ _).mp found
    have safe := checkedAbsolute_sound accepted.1 inside
    exact ⟨_, by simp [run, checkedValue, safe.2], accepted.2 ▸ safe.1⟩

def BinaryOperator.check : BinaryOperator → Interval → Interval → CheckResult
  | .add => checkedAdd | .subtract => checkedSubtract | .multiply => checkedMultiply
  | .divide => checkedDivide | .modulo => checkedModulo | .remainder => checkedRemainder

def BinaryOperator.run : BinaryOperator → Int → Int → Option Int
  | .add, a, b => checkedValue (a + b)
  | .subtract, a, b => checkedValue (a - b)
  | .multiply, a, b => checkedValue (a * b)
  | .divide, a, b => if DivideDefined a b then checkedValue (a.tdiv b) else none
  | .modulo, a, b => if ModuloDefined a b then checkedValue (a.fmod b) else none
  | .remainder, a, b => if RemainderDefined a b then checkedValue (a.tmod b) else none

theorem BinaryOperator.sound {op : BinaryOperator} {left right output : Interval} {a b : Int}
    (found : accepted (op.check left right) = some output) (l : left.Contains a) (r : right.Contains b) :
    ∃ result, op.run a b = some result ∧ output.Contains result := by
  have checked := (accepted_iff _ _).mp found
  rw [← checked.2]
  cases op with
  | add =>
    have safe := checkedAdd_sound checked.1 l r
    exact ⟨a + b, by simp [run, checkedValue, safe.2], safe.1⟩
  | subtract =>
    have safe := checkedSubtract_sound checked.1 l r
    exact ⟨a - b, by simp [run, checkedValue, safe.2], safe.1⟩
  | multiply =>
    have safe := checkedMultiply_sound checked.1 l r
    exact ⟨a * b, by simp [run, checkedValue, safe.2], safe.1⟩
  | divide =>
    have safe := checkedDivide_sound checked.1 l r
    exact ⟨a.tdiv b, by simp [run, checkedValue, safe.2.1, safe.2.2], safe.1⟩
  | modulo =>
    have safe := checkedModulo_sound checked.1 l r
    exact ⟨a.fmod b, by simp [run, checkedValue, safe.2.1, safe.2.2], safe.1⟩
  | remainder =>
    have safe := checkedRemainder_sound checked.1 l r
    exact ⟨a.tmod b, by simp [run, checkedValue, safe.2.1, safe.2.2], safe.1⟩

inductive IntegerOperand
  | existing (expression : Integer.Expr)
  | call (key : Key)
  | indexed (array : ArrayDescriptor) (index : IntegerOperand)
  | unary (op : UnaryOperator) (value : IntegerOperand)
  | binary (op : BinaryOperator) (left right : IntegerOperand)

def IntegerOperand.infer (checker : Checker) (flow : Predicate.Flow) : IntegerOperand → Option Interval
  | .existing expression => expression.infer flow.scalars
  | .call key => if key.kind ≠ .integer then none else
    (checker flow key).bind fun domain => match domain with
    | .integer bounds => accepted (checked bounds)
    | _ => none
  | .indexed array index => (index.infer checker flow).bind (arrayReadRange flow.scalars array)
  | .unary op value => (value.infer checker flow).bind op.infer
  | .binary op left right => (left.infer checker flow).bind fun a =>
      (right.infer checker flow).bind fun b => accepted (op.check a b)

def IntegerOperand.evaluate (evaluator : Evaluator) (state : State) : IntegerOperand → Option Int
  | .existing expression => expression.checkedEvaluate state.integers
  | .call key => if key.kind ≠ .integer then none else
    (evaluator state key).bind fun result => match result with
    | .integer value => checkedValue value
    | _ => none
  | .indexed array index => (index.evaluate evaluator state).bind fun i =>
    if array.bounds.Contains i then checkedValue (array.project state.integers i) else none
  | .unary op value => (value.evaluate evaluator state).bind op.run
  | .binary op left right => (left.evaluate evaluator state).bind fun a =>
      (right.evaluate evaluator state).bind (op.run a)

theorem IntegerOperand.sound {caller : Caller} {checker : Checker} {evaluator : Evaluator}
    (nested : Agrees caller.Allows checker evaluator) {flow : Predicate.Flow} {state : State}
    (allowed : caller.Allows flow state) (expression : IntegerOperand) {bounds : Interval}
    (inferred : expression.infer checker flow = some bounds) :
    ∃ value, expression.evaluate evaluator state = some value ∧ bounds.Contains value := by
  obtain ⟨rejected, permission⟩ := allowed.2.2
  induction expression generalizing bounds with
  | existing expression =>
    exact ⟨expression.evaluate state.integers, expression.inferred_execution inferred permission.2,
      (expression.infer_sound inferred permission.2).1⟩
  | call key =>
    simp only [infer] at inferred
    split at inferred
    · contradiction
    · rename_i kind
      simp only [Option.bind_eq_some_iff] at inferred
      obtain ⟨domain, found, inferred⟩ := inferred
      cases domain with
      | boolean | array => contradiction
      | integer interval =>
        have check := (accepted_iff _ _).mp inferred
        obtain ⟨value, read, inside⟩ := nested flow key (.integer interval) found state allowed
        cases value with
        | boolean | array => contradiction
        | integer value =>
          have safe := checked_sound check.1 inside
          exact ⟨value, by simp only [evaluate, ite_eq_right kind, read, Option.bind_some,
            checkedValue, ite_eq_left safe.2], check.2 ▸ safe.1⟩
  | indexed array index ih =>
    simp only [infer, Option.bind_eq_some_iff] at inferred
    obtain ⟨indices, checkedIndex, read⟩ := inferred
    obtain ⟨i, result, inside⟩ := ih checkedIndex
    have safe := arrayReadRange_sound read permission.2 inside
    exact ⟨_, by simp only [evaluate, result, Option.bind_some, ite_eq_left safe.1, checkedValue,
      ite_eq_left safe.2.2], safe.2.1⟩
  | unary op value ih =>
    simp only [infer, Option.bind_eq_some_iff] at inferred
    obtain ⟨input, checkedInput, operated⟩ := inferred
    obtain ⟨v, read, inside⟩ := ih checkedInput
    obtain ⟨result, calculated, contained⟩ := UnaryOperator.sound operated inside
    exact ⟨result, by simp [evaluate, read, calculated], contained⟩
  | binary op left right ihl ihr =>
    simp only [infer, Option.bind_eq_some_iff] at inferred
    obtain ⟨l, leftChecked, r, rightChecked, operated⟩ := inferred
    obtain ⟨a, first, withinL⟩ := ihl leftChecked
    obtain ⟨b, second, withinR⟩ := ihr rightChecked
    obtain ⟨result, calculated, contained⟩ := BinaryOperator.sound operated withinL withinR
    exact ⟨result, by simp [evaluate, first, second, calculated], contained⟩

def IntegerOperand.isStatic (names : Mutability) : IntegerOperand → Bool
  | .existing expression => expression.isStatic names
  | .call _ | .indexed _ _ => false
  | .unary _ expression => expression.isStatic names
  | .binary _ left right => left.isStatic names && right.isStatic names

def IntegerOperand.calls : IntegerOperand → List Key
  | .existing _ => []
  | .call key => [key]
  | .indexed _ index | .unary _ index => index.calls
  | .binary _ left right => left.calls ++ right.calls

theorem IntegerOperand.call_nonstatic (expression : IntegerOperand) (names : Mutability) {key : Key}
    (present : key ∈ expression.calls) : expression.isStatic names = false := by
  induction expression with
  | existing => simp [calls] at present
  | call | indexed => rfl
  | unary _ _ ih => exact ih present
  | binary _ _ _ ihl ihr =>
    rcases List.mem_append.mp present with left | right
    · simp [isStatic, ihl left]
    · simp [isStatic, ihr right]

theorem IntegerOperand.existing_agrees (expression : Integer.Expr) (checker : Checker)
    (evaluator : Evaluator) (flow : Predicate.Flow) (state : State) :
    (existing expression).infer checker flow = expression.infer flow.scalars ∧
    (existing expression).evaluate evaluator state = expression.checkedEvaluate state.integers := ⟨rfl, rfl⟩

end Silver.ScalarFunctions.Occurrence
