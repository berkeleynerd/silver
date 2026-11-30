module

public import Silver.ScalarCallIntegerOperands
public import Silver.ScalarInitializerCellIntervals

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Integer ArrayBindings.InitializerCells

/-- A scalar declaration and an Integer aggregate component take the same
nonempty inferred interval, including both endpoints in the declared subtype. -/
def captureInteger (checker : Checker) (flow : Predicate.Flow) (declared : Interval)
    (term : IntegerOperand) : Option Interval := do
  let bounds ← term.infer checker flow
  if !bounds.isEmpty && bounds.included declared then some bounds else none

theorem captureInteger_sound {caller : Caller} {checker : Checker} {evaluator : Evaluator}
    (calls : Agrees caller.Allows checker evaluator) {flow : Predicate.Flow} {state : State}
    (allowed : caller.Allows flow state) {declared bounds : Interval} {term : IntegerOperand}
    (checked : captureInteger checker flow declared term = some bounds) :
    WithinComponent bounds declared ∧ ∃ value, term.evaluate evaluator state = some value ∧ bounds.Contains value := by
  obtain ⟨inferred, found, chosen⟩ := Option.bind_eq_some_iff.mp checked
  split at chosen
  · rename_i includes
    cases chosen
    obtain ⟨nonempty, included⟩ := Bool.and_eq_true_iff.mp includes
    have ordered : bounds.lower ≤ bounds.upper := by
      simpa only [Interval.isEmpty, Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt] using nonempty
    have inhabited : bounds.isEmpty = false := by simpa only [Bool.not_eq_true'] using nonempty
    have endpoints : declared.lower ≤ bounds.lower ∧ bounds.upper ≤ declared.upper := by
      simpa only [Interval.included, inhabited, Bool.false_or, decide_eq_true_eq] using included
    exact ⟨⟨ordered, endpoints⟩, term.sound calls allowed found⟩
  · contradiction

end Silver.ScalarFunctions.Initializers
