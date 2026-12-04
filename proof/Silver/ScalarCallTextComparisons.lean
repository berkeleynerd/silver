module

public import Silver.ScalarInitializerText

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Compose Predicate Initializers

inductive TextOperator
  | string (unequal : Bool)
  | character (op : Predicate.Comparison)

def TextOperator.compare : TextOperator → Source → Source → Bool
  | .string unequal, a, b => if unequal then decide (a ≠ b) else decide (a = b)
  | .character op, a, b => op.evaluate (a.headD 32) (b.headD 32)

def oneCharacter : LengthSummary := .ofExact (.fixed 1 : Bindings.Bound).summary

def TextOperator.accepts (op : TextOperator) (path : PathFacts.Context)
    (a b : LengthSummary) : Bool :=
  match op with
  | .string _ => fitsLengthSummary path a && fitsLengthSummary path b
  | .character _ => decide (a = oneCharacter ∧ b = oneCharacter)

def TextOperator.outcome (op : TextOperator) (flow : Flow) (a b : LengthSummary) (truth : Bool) : Flow :=
  match op with
  | .string unequal =>
      if unequal != truth then {flow with path := refineLengthOverlap flow.path a b} else flow
  | .character _ => flow

/-- The native path field is bounded at every valid reader entry. Make its
domain test executable for the abstract interpreter on arbitrary raw flows. -/
def textPathBounded (path : PathFacts.Context) : Bool := match path.validLengths with
  | none => true
  | some span => decide (max span.lower span.upper ≤ maxSourceLength)

theorem textPathBounded_iff (path : PathFacts.Context) :
    textPathBounded path = true ↔ path.Bounded := by
  cases found : path.validLengths <;> simp [textPathBounded, PathFacts.Context.Bounded,
    PathFacts.Region.Bounded, found]

structure TextRelation where
  op : TextOperator
  names : TextNames
  left : TextTerm
  right : TextTerm

def TextRelation.Readable (relation : TextRelation) (caller : Caller) : Prop :=
  relation.names.Describes caller.shape ∧ relation.left.usesArgument = false ∧ relation.right.usesArgument = false

def TextRelation.analyze (relation : TextRelation) (caller : Caller) (checker : Checker) (flow : Flow) :
    Option (Bool → Flow) := do
  let a ← relation.left.inferLength relation.names caller checker flow
  let b ← relation.right.inferLength relation.names caller checker flow
  if textPathBounded flow.path && relation.op.accepts flow.path a b then
    some (relation.op.outcome flow a b)
  else none

def TextRelation.evaluate (relation : TextRelation) (evaluator : Evaluator) (state : State) : Option Bool := do
  let values := relation.names.byteStore state.values
  let a ← relation.left.evaluateBytes values evaluator state
  let b ← relation.right.evaluateBytes values evaluator state
  some (relation.op.compare a b)

/-- The two operands are bounded on the reached path. A Character comparison
reads one byte from either operand for every concrete state. -/
theorem TextOperator.lengths {op : TextOperator} {path : PathFacts.Context} {a b : LengthSummary}
    {input left right : Nat} {valid rejected : Bool} (pathAllows : path.Allows valid input rejected)
    (la : a.Contains input left) (lb : b.Contains input right) (checked : op.accepts path a b = true) :
    match op with
    | .string _ => left ≤ maxSourceLength ∧ right ≤ maxSourceLength
    | .character _ => left = 1 ∧ right = 1 := by
  cases op with
  | string unequal =>
      obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp checked
      exact ⟨Nat.le_trans la.2.2 (fitsLengthSummary_sound pathAllows la first),
        Nat.le_trans lb.2.2 (fitsLengthSummary_sound pathAllows lb second)⟩
  | character op =>
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true checked
      exact ⟨by simpa [oneCharacter, LengthSummary.ofExact_contains, Bindings.Bound.summary, Bindings.Summary.length] using la,
        by simpa [oneCharacter, LengthSummary.ofExact_contains, Bindings.Bound.summary, Bindings.Summary.length] using lb⟩

theorem TextOperator.outcome_flow {flow : Flow} {state : State} {a b : LengthSummary}
    {left right : Source} {rejected : Bool} (op : TextOperator)
    (allowed : flow.Allows state.inputValid state.input.length rejected state.integers)
    (la : a.Contains state.input.length left.length) (lb : b.Contains state.input.length right.length) :
    (op.outcome flow a b (op.compare left right)).Allows state.inputValid state.input.length rejected state.integers := by
  cases op with
  | character op => exact allowed
  | string unequal =>
      by_cases same : left = right
      · subst right
        have refined : ({flow with path := refineLengthOverlap flow.path a b} : Flow).Allows
            state.inputValid state.input.length rejected state.integers :=
          ⟨refineLengthOverlap_sound allowed.1 la lb, allowed.2⟩
        cases unequal <;> simpa [outcome, compare] using refined
      · cases unequal <;> simpa [outcome, compare, same] using allowed

theorem TextOperator.outcome_sound {caller : Caller} {flow : Flow} {state : State} {a b : LengthSummary}
    {left right : Source} (op : TextOperator) (allowed : caller.Allows flow state)
    (la : a.Contains state.input.length left.length) (lb : b.Contains state.input.length right.length) :
    caller.Allows (op.outcome flow a b (op.compare left right)) state := by
  obtain ⟨invariant, strings, rejected, incoming⟩ := allowed
  exact ⟨invariant, strings, rejected, op.outcome_flow (state := state) incoming la lb⟩

theorem TextRelation.sound_flow {caller : Caller} {checker : Checker} {evaluator : Evaluator}
    {flow : Flow} {state : State} {branches : Bool → Flow} (relation : TextRelation)
    (nested : Agrees caller.Allows checker evaluator) (readable : relation.Readable caller)
    (allowed : caller.Allows flow state) {rejected : Bool}
    (incoming : flow.Allows state.inputValid state.input.length rejected state.integers)
    (checked : relation.analyze caller checker flow = some branches) :
    ∃ value, relation.evaluate evaluator state = some value ∧
      (branches value).Allows state.inputValid state.input.length rejected state.integers := by
  obtain ⟨a, left, tail⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨b, right, last⟩ := Option.bind_eq_some_iff.mp tail
  split at last
  · rename_i ok
    cases last
    have bounded := (textPathBounded_iff _).mp (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨x, rx, _, lx⟩ := relation.left.length_sound readable.1 nested allowed bounded readable.2.1 left
    obtain ⟨y, ry, _, ly⟩ := relation.right.length_sound readable.1 nested allowed bounded readable.2.2 right
    exact ⟨_, by simp [evaluate, rx, ry], relation.op.outcome_flow (state := state) incoming lx ly⟩
  · contradiction

theorem TextRelation.sound {caller : Caller} {checker : Checker} {evaluator : Evaluator}
    {flow : Flow} {state : State} {branches : Bool → Flow} (relation : TextRelation)
    (nested : Agrees caller.Allows checker evaluator) (readable : relation.Readable caller)
    (allowed : caller.Allows flow state) (checked : relation.analyze caller checker flow = some branches) :
    ∃ value, relation.evaluate evaluator state = some value ∧ caller.Allows (branches value) state := by
  obtain ⟨rejected, incoming⟩ := allowed.2.2
  obtain ⟨value, executed, selected⟩ := relation.sound_flow nested readable allowed incoming checked
  exact ⟨value, executed, allowed.1, allowed.2.1, rejected, selected⟩

end Silver.ScalarFunctions.Occurrence
