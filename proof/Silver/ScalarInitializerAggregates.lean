module

public import Silver.ScalarCallBooleanOperands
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

/-- All component expressions see the same pre-aggregate caller stores and
flow. The arrays are installed only after every component has been evaluated. -/
theorem integer_aggregate_sound {caller : Caller} {checker : Checker} {evaluator : Evaluator}
    (calls : Agrees caller.Allows checker evaluator) {flow : Predicate.Flow} {state : State}
    (allowed : caller.Allows flow state) (component : Interval) (terms : List IntegerOperand)
    {pairs : List Interval} (checked : terms.mapM (captureInteger checker flow component) = some pairs) :
    ∃ values, terms.mapM (IntegerOperand.evaluate evaluator state) = some values ∧ SegmentFits component pairs values := by
  induction terms generalizing pairs with
  | nil => cases checked; exact ⟨[], rfl, rfl, fun _ h => by simp at h⟩
  | cons term rest ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at checked
    obtain ⟨head, one, tail, more, rfl⟩ := checked
    obtain ⟨bounded, value, read, inside⟩ := captureInteger_sound calls allowed one
    obtain ⟨values, reads, fits⟩ := ih more
    refine ⟨value :: values, by simp [List.mapM_cons, read, reads], by simp [fits.length], ?_⟩
    intro i h
    cases i with
    | zero => exact ⟨bounded, inside⟩
    | succ i => exact fits.fits i (Nat.lt_of_succ_lt_succ h)

theorem boolean_aggregate_sound {caller : Caller} {checker : Checker} {evaluator : Evaluator}
    (calls : Agrees caller.Allows checker evaluator) {flow : Predicate.Flow} {state : State}
    (allowed : caller.Allows flow state) (terms : List BooleanOperand)
    (readable : ∀ term ∈ terms, term.Readable caller)
    (checked : terms.all (fun term => (term.analyze caller checker flow).isSome) = true) :
    ∃ values, terms.mapM (BooleanOperand.evaluate evaluator state) = some values ∧ values.length = terms.length := by
  induction terms with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons term rest ih =>
    obtain ⟨one, more⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨_, analyzed⟩ := Option.isSome_iff_exists.mp one
    obtain ⟨value, read, _⟩ := term.sound calls (readable term List.mem_cons_self) allowed analyzed
    obtain ⟨values, reads, length⟩ := ih (fun t m => readable t (List.mem_cons_of_mem _ m)) more
    exact ⟨value :: values, by simp [List.mapM_cons, read, reads], by simp [length]⟩

/-- Read precisely the interval installed in the native physical slot that
corresponds to this semantic array address. Other addresses keep their facts. -/
def installRanges (before : Ranges) (item : ArrayBindings.Binding) (pairs : List Interval) : Ranges :=
  fun cell => if item.descriptor.base ≤ cell ∧ cell - item.descriptor.base < pairs.length then
    some (pairs.getD (cell - item.descriptor.base) (.singleton 0)) else before cell

theorem installRanges_at (before : Ranges) (cells : Storage) (item : ArrayBindings.Binding)
    (pairs : List Interval) (i : Nat) (within : i < pairs.length) :
    installRanges before item pairs (item.descriptor.base + i) =
      some (install cells item.offset pairs (item.offset + 1 + i)) := by
  rw [install_at _ _ _ _ within]
  simp [installRanges, within, List.getD_eq_getElem?_getD]

theorem installRanges_fits {before : Ranges} {store : Store} (fitting : Fits before store)
    (item : ArrayBindings.Binding) {pairs : List Interval} {values : List Int}
    (segment : SegmentFits item.componentBounds pairs values) :
    Fits (installRanges before item pairs) (item.descriptor.initializeValues store values) := by
  intro cell b found
  unfold installRanges at found
  unfold ArrayDescriptor.initializeValues
  rw [segment.length]
  split at found
  · rename_i inside
    cases found
    rw [ite_eq_left inside]
    have actual : cell - item.descriptor.base < values.length := segment.length.symm ▸ inside.2
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside.2, Option.getD_some,
      List.getElem?_eq_getElem actual, getElem!_pos values (cell - item.descriptor.base) actual] using (segment.fits _ inside.2).2
  · rename_i outside
    simpa only [outside, ↓reduceIte] using fitting cell b found

end Silver.ScalarFunctions.Initializers
