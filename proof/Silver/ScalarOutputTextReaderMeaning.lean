module

public import Silver.ScalarOutputTextWorkerContracts
public import Silver.ComposeContracts

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource
open Compose Compose.Expressions ScalarReadEffects

/-! Interpret the current String scanner from the selected step/tail bodies
and the executable reader's proved functional postcondition. All non-state
arguments are fixed at the same native call. The state domain is the complete
Expression_State subtype plus Valid_Expression_State, including failed and
already-complete inputs; no expression-success assumption is required. -/

structure Calls where
  step : Scan → Scan
  tail : Scan → Result
  expression : Nat → Result

def seed (p : Nat) : Scan := ⟨{position := p}, noReads⟩

theorem seed_valid (text : Source) (p : Nat) (within : p ≤ text.length + 1) :
    NativeScan text (seed p).toExpressionState where
  base := by
    simp only [seed, ValidScan, ValidCursor]
    omega
  firstIndex := by change (Integer.Interval.singleton 1).Bounded; decide
  lastIndex := by change (Integer.Interval.singleton 0).Bounded; decide

def StateDomain (text : Source) (state : Scan) : Prop :=
  NativeScan text state.toExpressionState ∧ state.reads.Canonical

structure Equations (calls : Calls) (text : Source) (elaborating : Bool)
    (read : Nat → Atom) : Prop where
  step : ∀ state, StateDomain text state →
    calls.step state = stepTree.eval ⟨text, elaborating, state, operand text read state⟩
  tail : ∀ state, StateDomain text state →
    calls.tail state =
      if state.position = 0 then invalid else if state.complete then state.result else
        let next := calls.step state
        if next.position = 0 then invalid else if next.complete then next.result else calls.tail next
  expression : ∀ p, p ≤ text.length + 1 → calls.expression p = calls.tail (seed p)

/-- These are the runtime step postcondition and represented record bounds,
not an assumed parser-result or membership equation. -/
structure Returns (calls : Calls) (text : Source) : Prop where
  step : ∀ state, StateDomain text state → StateDomain text (calls.step state)
  progress : ∀ state, StateDomain text state →
    (calls.step state).position = 0 ∨ (calls.step state).complete = true ∨
      state.position < (calls.step state).position

namespace Equations
variable {calls : Calls} {text : Source} {elaborating : Bool} {read : Nat → Atom}
variable (equations : Equations calls text elaborating read) (returns : Returns calls text)

include equations in
theorem step_eq {state : Scan} (valid : StateDomain text state) :
    calls.step state = NativeText.step text elaborating read state :=
  (equations.step state valid).trans (physical_step text elaborating read state)

theorem tail_eq (equations : Equations calls text elaborating read) (returns : Returns calls text)
    (state : Scan) (valid : StateDomain text state) :
    calls.tail state = NativeText.tail text elaborating read state := by
  have same := equations.step_eq valid
  have nextValid := returns.step state valid
  have progress := returns.progress state valid
  have bounded : (calls.step state).position ≤ text.length + 1 := nextValid.1.base.1
  have modelBound : (NativeText.step text elaborating read state).position ≤ text.length + 1 := same ▸ bounded
  have modelProgress : (NativeText.step text elaborating read state).position = 0 ∨
      (NativeText.step text elaborating read state).complete = true ∨
      state.position < (NativeText.step text elaborating read state).position := same ▸ progress
  rw [equations.tail state valid, tail_unfold_of_progress text elaborating read state modelBound modelProgress, ← same]
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  next active unfinished =>
    exact tail_eq equations returns (calls.step state) nextValid
termination_by text.length + 1 - state.position
decreasing_by
  exact step_rank text state (calls.step state) bounded progress (by assumption)
    (Bool.eq_false_iff.mpr (by assumption))

include equations returns in
theorem expression_eq (p : Nat) (within : p ≤ text.length + 1) :
    calls.expression p = NativeText.expression text elaborating read p := by
  rw [equations.expression p within,
    equations.tail_eq returns (seed p) ⟨seed_valid text p within, noReads_canonical⟩]
  rfl

end Equations

/-- Bind the interpreted current reader to the selected native functional
postcondition. This concludes full result equality, including every read bit,
from the step and tail equations; it does not assume a whole-reader answer. -/
theorem ContractChecked.expression_meaning {tokens : List String} (source : ContractChecked tokens)
    {calls : Calls} {text : Source} {elaborating : Bool} {read : Nat → Atom}
    (equations : Equations calls text elaborating read) (returns : Returns calls text)
    (p : Nat) (within : p ≤ text.length + 1) :
    SourceBridge.functionHeader "expression_at" ";" tokens = some expressionSpecification ∧
      calls.expression p = NativeText.expression text elaborating read p :=
  ⟨source.expressionDeclaration, equations.expression_eq returns p within⟩

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource
