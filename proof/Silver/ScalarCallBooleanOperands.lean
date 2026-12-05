module

public import Silver.ScalarCallOperandErasure
public import Silver.ScalarCallTextComparisons

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence

inductive BooleanOperation
  | eager (operator : Boolean.Operator)
  | compare (unequal : Bool)

def BooleanOperation.run : BooleanOperation → Bool → Bool → Bool
  | .eager operator => operator.evaluate
  | .compare unequal => fun a b => if unequal then a != b else a == b

inductive BooleanOperand
  | existing (condition : Predicate.Condition)
  | call (key : Key)
  | scalarCompare (op : Integer.Comparison) (left right : IntegerOperand)
  | textCompare (relation : TextRelation)
  | indexed (array : Boolean.ArrayDescriptor) (index : IntegerOperand)
  | grouped (inner : BooleanOperand)
  | negated (inner : BooleanOperand)
  /-- An `and then` reaches the right operand on true, an `or else` on false. -/
  | shortCircuit (reachesOn : Bool) (left right : BooleanOperand)
  | eager (op : BooleanOperation) (left right : BooleanOperand)

def BooleanOperand.calls : BooleanOperand → List Key
  | .existing _ => []
  | .call key => [key]
  | .scalarCompare _ left right => left.calls ++ right.calls
  | .textCompare relation => relation.left.calls ++ relation.right.calls
  | .indexed _ index => index.calls
  | .grouped inner | .negated inner => inner.calls
  | .shortCircuit _ left right | .eager _ left right => left.calls ++ right.calls

def BooleanOperand.Readable (caller : Caller) : BooleanOperand → Prop
  | .existing condition => condition.Readable caller.validityAllowed caller.shape caller.booleans
  | .call _ | .scalarCompare _ _ _ => True
  | .textCompare relation => relation.Readable caller
  | .indexed array _ => array.initialized caller.booleans = true
  | .grouped inner | .negated inner => inner.Readable caller
  | .shortCircuit _ left right | .eager _ left right => left.Readable caller ∧ right.Readable caller

abbrev OutcomeFlows := Bool → Predicate.Flow

/-- Only a call-free original comparison can carry an existing static guard. -/
def comparisonFlows (caller : Caller) (flow : Predicate.Flow)
    (op : Integer.Comparison) (left right : IntegerOperand) : OutcomeFlows :=
  match left.callFree, right.callFree with
  | some l, some r => fun truth =>
      {flow with scalars := Integer.refineComparison caller.analysis flow.scalars op l r truth}
  | _, _ => fun _ => flow

def shortCircuitFlows (reachesOn : Bool) (left right : OutcomeFlows) : OutcomeFlows :=
  fun truth => if truth = reachesOn then right truth else (left truth).join (right truth)

/-- Every syntactic operand is checked. Both alternatives of a Boolean call
retain the incoming facts, regardless of its arguments or its defining body. -/
def BooleanOperand.analyze (caller : Caller) (checker : Checker) (flow : Predicate.Flow) :
    BooleanOperand → Option OutcomeFlows
  | .existing condition =>
      if condition.checkBounds caller.shape caller.analysis flow caller.booleans then
        some (condition.refine caller.shape caller.analysis flow) else none
  | .call key =>
      if key.kind = .boolean ∧ checker flow key = some .boolean then some (fun _ => flow) else none
  | .scalarCompare op left right =>
      if (left.infer checker flow).isSome && (right.infer checker flow).isSome then
        some (comparisonFlows caller flow op left right) else none
  | .textCompare relation => relation.analyze caller checker flow
  | .indexed array index => (index.infer checker flow).bind fun bounds =>
      if array.initialized caller.booleans && Integer.arrayIndexCheck array.layout bounds then
        some (fun _ => flow) else none
  | .grouped inner => inner.analyze caller checker flow
  | .negated inner => (inner.analyze caller checker flow).map fun flows truth => flows (!truth)
  | .shortCircuit reachesOn left right => (left.analyze caller checker flow).bind fun l =>
      (right.analyze caller checker (l reachesOn)).map (shortCircuitFlows reachesOn l)
  | .eager _ left right => (left.analyze caller checker flow).bind fun _ =>
      (right.analyze caller checker flow).map fun _ _ => flow

def BooleanOperand.evaluate (evaluator : Evaluator) (state : State) : BooleanOperand → Option Bool
  | .existing condition =>
      condition.checkedEvaluate state.values state.input state.inputValid state.integers state.booleans
  | .call key => if key.kind ≠ .boolean then none else (evaluator state key).bind fun result =>
      match result with | .boolean value => some value | _ => none
  | .scalarCompare op left right => (left.evaluate evaluator state).bind fun a =>
      (right.evaluate evaluator state).map (op.evaluate a)
  | .textCompare relation => relation.evaluate evaluator state
  | .indexed array index => (index.evaluate evaluator state).bind fun i =>
      if array.bounds.Contains i then some (array.project state.booleans i) else none
  | .grouped inner => inner.evaluate evaluator state
  | .negated inner => (inner.evaluate evaluator state).map Bool.not
  | .shortCircuit reachesOn left right => (left.evaluate evaluator state).bind fun value =>
      if value = reachesOn then right.evaluate evaluator state else some value
  | .eager op left right => (left.evaluate evaluator state).bind fun a =>
      (right.evaluate evaluator state).map (op.run a)

private theorem callFree_value {term : IntegerOperand} {plain : Integer.Expr} {checker : Checker}
    {evaluator : Evaluator} {flow : Predicate.Flow} {state : State} {bounds : Integer.Interval} {value : Int}
    (erased : term.callFree = some plain) (checked : term.infer checker flow = some bounds)
    (fits : Integer.Fits flow.scalars state.integers) (read : term.evaluate evaluator state = some value) :
    plain.evaluate state.integers = value := by
  have same := term.callFree_agrees erased checker evaluator flow state (fun _ => false)
  have executed := plain.inferred_execution (same.1.symm.trans checked) fits
  exact Option.some.inj (executed.symm.trans (same.2.1.symm.trans read))

private theorem comparisonFlows_sound {caller : Caller} {flow : Predicate.Flow} {state : State}
    {checker : Checker} {evaluator : Evaluator} {op : Integer.Comparison} {left right : IntegerOperand}
    {l r : Integer.Interval} {a b : Int} {rejected : Bool}
    (allowed : flow.Allows state.inputValid state.input.length rejected state.integers)
    (checkedL : left.infer checker flow = some l) (checkedR : right.infer checker flow = some r)
    (first : left.evaluate evaluator state = some a) (second : right.evaluate evaluator state = some b) :
    (comparisonFlows caller flow op left right (op.evaluate a b)).Allows
      state.inputValid state.input.length rejected state.integers := by
  cases erasedL : left.callFree with
  | none => simpa only [comparisonFlows, erasedL] using allowed
  | some exprL =>
    cases erasedR : right.callFree with
    | none => simpa only [comparisonFlows, erasedL, erasedR] using allowed
    | some exprR =>
      simp only [comparisonFlows, erasedL, erasedR]
      refine ⟨allowed.1, Integer.refineComparison_sound allowed.2 ?_⟩
      rw [callFree_value erasedL checkedL allowed.2 first, callFree_value erasedR checkedR allowed.2 second]

/-- Every reached operand and branch join preserves the input and rejection
status of the state in which the guard executes. -/
theorem BooleanOperand.sound_flow {caller : Caller} {checker : Checker} {evaluator : Evaluator}
    (nested : Agrees caller.Allows checker evaluator) (term : BooleanOperand)
    {flow : Predicate.Flow} {flows : OutcomeFlows} {state : State} {rejected : Bool}
    (readable : term.Readable caller) (invariant : caller.stateInvariant state)
    (strings : Bindings.Fits caller.shape state.input state.values)
    (allowed : flow.Allows state.inputValid state.input.length rejected state.integers)
    (analyzed : term.analyze caller checker flow = some flows) :
    ∃ value, term.evaluate evaluator state = some value ∧
      (flows value).Allows state.inputValid state.input.length rejected state.integers := by
  have permits {f : Predicate.Flow} (permission : f.Allows state.inputValid state.input.length rejected state.integers) :
      caller.Allows f state := ⟨invariant, strings, rejected, permission⟩
  induction term generalizing flow flows with
  | existing condition =>
    simp only [analyze] at analyzed
    split at analyzed
    · rename_i checked
      cases analyzed
      exact ⟨_, condition.checkedEvaluate_of_checkBounds strings readable allowed checked,
        condition.refine_sound strings readable allowed⟩
    · contradiction
  | call key =>
    simp only [analyze] at analyzed
    split at analyzed
    · rename_i checked
      cases analyzed
      obtain ⟨value, executed, returned⟩ := nested flow key .boolean checked.2 state (permits allowed)
      cases value with
      | integer | array => contradiction
      | boolean value => exact ⟨value, by simp [evaluate, checked.1, executed], allowed⟩
    · contradiction
  | scalarCompare op left right =>
    simp only [analyze] at analyzed
    split at analyzed
    · rename_i checked
      cases analyzed
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
      obtain ⟨⟨l, checkedL⟩, ⟨r, checkedR⟩⟩ := checked
      obtain ⟨a, first, _⟩ := left.sound nested (permits allowed) checkedL
      obtain ⟨b, second, _⟩ := right.sound nested (permits allowed) checkedR
      exact ⟨_, by simp [evaluate, first, second], comparisonFlows_sound allowed checkedL checkedR first second⟩
    · contradiction
  | textCompare relation => exact relation.sound_flow nested readable (permits allowed) allowed analyzed
  | indexed array index =>
    simp only [analyze, Option.bind_eq_some_iff] at analyzed
    obtain ⟨bounds, inferred, selected⟩ := analyzed
    split at selected
    · rename_i checked
      cases selected
      obtain ⟨value, read, inside⟩ := index.sound nested (permits allowed) inferred
      have boundsOk := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
      have fits : array.bounds.Contains value := ⟨Int.le_trans boundsOk.2.2.1 inside.1,
        Int.le_trans inside.2 boundsOk.2.2.2⟩
      exact ⟨array.project state.booleans value, by simp [evaluate, read, fits], allowed⟩
    · contradiction
  | grouped _ ih => exact ih readable allowed analyzed
  | negated inner ih =>
    obtain ⟨out, checked, rfl⟩ := Option.map_eq_some_iff.mp analyzed
    obtain ⟨v, read, fits⟩ := ih readable allowed checked
    exact ⟨!v, by simp [evaluate, read], by simpa only [Bool.not_not] using fits⟩
  | shortCircuit reachesOn left right ihl ihr =>
    obtain ⟨l, checkedL, remaining⟩ := Option.bind_eq_some_iff.mp analyzed
    obtain ⟨r, checkedR, rfl⟩ := Option.map_eq_some_iff.mp remaining
    obtain ⟨a, first, fitsL⟩ := ihl readable.1 allowed checkedL
    by_cases go : a = reachesOn
    · subst a
      obtain ⟨b, second, fitsR⟩ := ihr readable.2 fitsL checkedR
      refine ⟨b, by simp [evaluate, first, second], ?_⟩
      unfold shortCircuitFlows
      split
      · exact fitsR
      · exact Predicate.Flow.join_right fitsR
    · exact ⟨a, by simp [evaluate, first, go],
        by simpa only [shortCircuitFlows, ite_eq_right go] using
          (Predicate.Flow.join_left (right := r a) fitsL)⟩
  | eager op left right ihl ihr =>
    obtain ⟨l, checkedL, remaining⟩ := Option.bind_eq_some_iff.mp analyzed
    obtain ⟨r, checkedR, rfl⟩ := Option.map_eq_some_iff.mp remaining
    obtain ⟨a, first, _⟩ := ihl readable.1 allowed checkedL
    obtain ⟨b, second, _⟩ := ihr readable.2 allowed checkedR
    exact ⟨op.run a b, by simp [evaluate, first, second], allowed⟩

/-- The checked value comes from executing only the reached operands. Its
outgoing flow still contains this caller state. -/
theorem BooleanOperand.sound {caller : Caller} {checker : Checker} {evaluator : Evaluator}
    (nested : Agrees caller.Allows checker evaluator) (term : BooleanOperand)
    {flow : Predicate.Flow} {flows : OutcomeFlows} {state : State}
    (readable : term.Readable caller) (allowed : caller.Allows flow state)
    (analyzed : term.analyze caller checker flow = some flows) :
    ∃ value, term.evaluate evaluator state = some value ∧ caller.Allows (flows value) state := by
  obtain ⟨rejected, incoming⟩ := allowed.2.2
  obtain ⟨value, executed, selected⟩ := term.sound_flow nested readable allowed.1 allowed.2.1 incoming analyzed
  exact ⟨value, executed, allowed.1, allowed.2.1, rejected, selected⟩

end Silver.ScalarFunctions.Occurrence
