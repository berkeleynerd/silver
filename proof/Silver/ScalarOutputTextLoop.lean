module

public import Silver.ComposeAtomAdmission
public import Silver.ScalarCallReadEffectWatch

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText
open Compose ScalarReadEffects

set_option maxRecDepth 4096

structure Atom extends ValueResult where
  reads : ReadEffect

structure Scan extends ExpressionState where
  reads : ReadEffect

structure Result extends ExpressionResult where
  reads : ReadEffect

inductive Action | invalid | unchanged | opened (after : Nat) | operand | join (after : Nat) | closed (after : Nat) | complete

def choose (text : Source) (elaborating : Bool) (state : ExpressionState) (atom : ValueResult) : Action :=
  let opened := fixedAfter text state.position "(" false
  let joined := fixedAfter text state.position "&" false
  let closed := fixedAfter text state.position ")" false
  if state.position = 0 then .invalid
  else if state.complete then .unchanged
  else if state.needOperand then
    if opened ≠ 0 then .opened opened
    else if atom.after = 0 ∨ atom.operands > maxExpressionOperands - state.operands ∨
        (elaborating = true ∧ state.dynamicCount = 0 ∧ atom.dynamicSeen = false ∧
          ((concatenatedFirst state atom).isEmpty = true ∨ (concatenatedLast state atom).isEmpty = true)) ∨
        atom.staticLength > maxSourceLength - state.staticLength ∨
        atom.minimumLength > maxSourceLength - state.minimumLength then .invalid
    else .operand
  else if joined ≠ 0 then .join joined
  else if closed ≠ 0 ∧ state.depth ≠ 0 then .closed closed
  else if state.depth = 0 then .complete else .invalid

def Action.update (elaborating : Bool) (state : ExpressionState) (atom : ValueResult) : Action → ExpressionState
  | .invalid => invalidExpressionState
  | .unchanged => state
  | .opened after => {state with position := after, depth := state.depth + 1}
  | .operand =>
    let exactBounds := elaborating && decide (state.dynamicCount = 0) && !atom.dynamicSeen
    {state with
      position := atom.after
      minimumLength := state.minimumLength + atom.minimumLength
      staticLength := state.staticLength + atom.staticLength
      dynamicCount := state.dynamicCount + (if atom.dynamicSeen then 1 else 0)
      operands := state.operands + atom.operands
      firstIndex := if exactBounds then concatenatedFirst state atom else .singleton 1
      lastIndex := if exactBounds then concatenatedLast state atom else .singleton 0
      namedSeen := state.namedSeen || atom.nonliteralSeen
      emptyValue := state.emptyValue || atom.emptyValue
      needOperand := false}
  | .join after => {state with position := after, needOperand := true}
  | .closed after => {state with position := after, depth := state.depth - 1}
  | .complete => {state with complete := true}

def Action.effect (state atom : ReadEffect) : Action → ReadEffect
  | .invalid => noReads
  | .operand => unionReads state atom
  | _ => state

def step (text : Source) (elaborating : Bool) (read : Nat → Atom) (s : Scan) : Scan :=
  let atom := read s.position
  let selected := choose text elaborating s.toExpressionState atom.toValueResult
  ⟨selected.update elaborating s.toExpressionState atom.toValueResult, selected.effect s.reads atom.reads⟩

/-- All admission and bound fields retain the existing flat scanner's behavior
when its operand result is supplied. The extra native field carries the read
mask and watched-object indication. -/
theorem original_step (text : Source) (names : BindingEnvironment) (state : Scan)
    (scalars : ScalarExpression.Environment) (hidden : Bool) (arrays : ArrayBindings.Table)
    (initials : ArrayBindings.Initials) (elaborating : Bool) (first : Nat) (read : Nat → Atom)
    (operand : (read state.position).toValueResult =
      valueAt text state.position names scalars hidden arrays initials elaborating first) :
    (step text elaborating read state).toExpressionState =
      expressionStep text names state.toExpressionState scalars hidden arrays initials elaborating first := by
  simp only [step, operand, choose, expressionStep]
  repeat' first | rfl | split

def invalid : Result := ⟨invalidExpression, noReads⟩

def Scan.result (s : Scan) : Result := ⟨s.toExpressionState.result, s.reads⟩

/-- The final branch totalizes a failed progress check outside the domain of a
native advancing operand reader. The walk uses a strictly decreasing number
of original bytes and never charges a group as an operand. -/
def tail (text : Source) (elaborating : Bool) (read : Nat → Atom) (state : Scan) : Result :=
  if state.position = 0 then invalid else if state.complete then state.result else
    let next := step text elaborating read state
    if next.position = 0 then invalid else if next.complete then next.result
    else if _advancing : text.length + 1 - next.position < text.length + 1 - state.position then
      tail text elaborating read next else invalid
termination_by text.length + 1 - state.position

def expression (text : Source) (elaborating : Bool) (read : Nat → Atom) (p : Nat) :=
  tail text elaborating read ⟨{position := p}, noReads⟩

structure SameScan (a b : Scan) : Prop where
  value : a.toExpressionState = b.toExpressionState
  reads : a.reads.stateReads = b.reads.stateReads

structure SameResult (a b : Result) : Prop where
  value : a.toExpressionResult = b.toExpressionResult
  reads : a.reads.stateReads = b.reads.stateReads

private theorem effect_mask (action : Action) {a b i j : ReadEffect}
    (before : a.stateReads = b.stateReads) (atom : i.stateReads = j.stateReads) :
    (action.effect a i).stateReads = (action.effect b j).stateReads := by
  cases action with
  | invalid => rfl
  | operand =>
    simp only [Action.effect, unionReads, before, atom]
  | unchanged | opened | join | closed | complete => exact before

theorem step_mask (text : Source) (elaborating : Bool) (a b : Nat → Atom) {s t : Scan}
    (same : SameScan s t) (reader : ∀ p, (a p).toValueResult = (b p).toValueResult ∧
      (a p).reads.stateReads = (b p).reads.stateReads) : SameScan (step text elaborating a s) (step text elaborating b t) := by
  obtain ⟨s, i⟩ := s
  obtain ⟨t, j⟩ := t
  obtain ⟨rfl, masks⟩ := same
  obtain ⟨eq, reads⟩ := reader s.position
  simp only [step, eq]
  exact ⟨rfl, effect_mask _ masks reads⟩

private theorem SameScan.final {s t : Scan} (same : SameScan s t) : SameResult s.result t.result :=
  ⟨congrArg ExpressionState.result same.value, same.reads⟩

/-- A change of watch can change the alias flag. It preserves every admission
field and state bit through grouping, concatenation, all failure exits and
terminal production of the full expression result. -/
theorem tail_mask (text : Source) (elaborating : Bool) (a b : Nat → Atom) (s t : Scan)
    (same : SameScan s t) (reader : ∀ p, (a p).toValueResult = (b p).toValueResult ∧
      (a p).reads.stateReads = (b p).reads.stateReads) : SameResult (tail text elaborating a s) (tail text elaborating b t) := by
  have pos := congrArg ExpressionState.position same.value
  have done := congrArg ExpressionState.complete same.value
  have next := step_mask text elaborating a b same reader
  have nextPos := congrArg ExpressionState.position next.value
  have nextDone := congrArg ExpressionState.complete next.value
  rw [tail, tail]
  simp only [pos, done, nextPos, nextDone]
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact same.final
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact next.final
  split
  · exact tail_mask text elaborating a b _ _ next reader
  · exact ⟨rfl, rfl⟩
termination_by text.length + 1 - t.position

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText
