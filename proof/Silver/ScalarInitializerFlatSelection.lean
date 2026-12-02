module

public import Silver.ScalarInitializerFlatGrammar

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.AtomSource
open ScalarFunctions.Initializers.PackageNoCalls (head)

def physicalLocals (f : Frame) (text : Source) (p : Nat) : Locals :=
  let first := skip text p
  let r := readReference text first
  ⟨first, r, head r, lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter,
    if r.qualifierFirst = 0 then ArrayBindings.lookup text f.arrays.items r.first r.after else 0⟩

def userCandidate (f : Frame) (text : Source) (l : Locals) : Prop :=
  f.catalog.role ≠ .noUserCalls ∧ (l.reference.qualifierFirst ≠ 0 ∨ (l.target = 0 ∧ symbol text l.reference.after 39 = 0))

instance (f : Frame) (text : Source) (l : Locals) : Decidable (userCandidate f text l) := by
  unfold userCandidate
  infer_instance

/-- All roles use the same native decision order. A scalar binding, including
a qualified one, wins before an otherwise visible function call. -/
def selected (f : Frame) (text : Source) (p : Nat) (mode : ArrayReadMode) : Value :=
  let l := physicalLocals f text p
  if l.first = 0 ∨ l.first > text.length then .invalid
  else if (ScalarLiteral.read text l.first).after ≠ 0 then .literal
  else if l.reference.after = 0 then .invalid
  else if masks f text l.reference then .invalid
  else if l.index ≠ 0 then .scalar
  else if userCandidate f text l then .call
  else if l.reference.qualifierFirst ≠ 0 then .invalid
  else if symbol text l.reference.after 39 ≠ 0 then .attribute
  else if l.target = 0 ∨ mode = .noElements ∨
      (mode = .mutableElements ∧ (ArrayBindings.binding f.arrays.items l.target).mutable = false) then .invalid
  else .array

private def choose (c : Calls) (f : Frame) (text : Source) (l : Locals) (mode : ArrayReadMode) (n : ScalarLiteral.Result) : Value :=
  if Guard.outside.eval c f text l mode n then .invalid
  else if Guard.number.eval c f text l mode n then .literal else afterLiteral.select (Guard.eval c f text l mode n)

set_option backward.dsimp.instances true

private theorem evaluate_choice (c : Calls) (f : Frame) (text : Source) (p : Nat) (mode : ArrayReadMode) :
    evaluate c f text p mode =
      let l := locals c f text p
      let n := c.number text l.first
      (choose c f text l mode n).eval c f text p l mode n := by
  simp only [evaluate, implementation, Body.eval, choose, Guard.eval]
  by_cases outside : (locals c f text p).first = 0 ∨ (locals c f text p).first > text.length <;>
    simp only [outside, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl


theorem evaluate_selected (user array) (f : Frame) (text : Source) (p : Nat) (mode : ArrayReadMode) :
    evaluate (modelCalls user array) f text p mode =
      let l := physicalLocals f text p
      (selected f text p mode).eval (modelCalls user array) f text p l mode (ScalarLiteral.read text l.first) := by
  rw [evaluate_choice]
  have fields : locals (modelCalls user array) f text p = physicalLocals f text p := rfl
  simp only [fields, show (modelCalls user array).number = ScalarLiteral.read from rfl]
  congr 1
  simp +instances only [choose, selected, afterLiteral, Alternatives.select, Guard.eval, modelCalls,
    userCandidate, masks, physicalLocals, decide_eq_true_eq, head, ne_eq]
  by_cases outside : skip text p = 0 ∨ skip text p > text.length <;>
    by_cases numeric : (ScalarLiteral.read text (skip text p)).after ≠ 0 <;>
    simp only [outside, numeric, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem selected_call {f : Frame} {text : Source} {p : Nat} {mode : ArrayReadMode} (chosen : selected f text p mode = .call) :
    let l := physicalLocals f text p
    l.index = 0 ∧ userCandidate f text l := by
  simp only [selected] at chosen
  repeat' first | contradiction | exact ⟨by omega, by assumption⟩ | split at chosen

theorem selected_scalar {f : Frame} {text : Source} {p : Nat} {mode : ArrayReadMode} (chosen : selected f text p mode = .scalar) :
    (physicalLocals f text p).index ≠ 0 := by
  simp only [selected] at chosen
  repeat' first | contradiction | assumption | split at chosen

end Silver.ScalarExpression.Native.OutputReader.AtomSource
