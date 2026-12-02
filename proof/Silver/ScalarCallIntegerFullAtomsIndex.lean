module

public import Silver.ScalarCallIntegerFullAtomsValues

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Predicate ScalarReadEffects ScalarExpression ScalarExpression.Native OutputReader ArrayBindings.InitializerCells

/-- A subscript's complete result is consumed before the native array reader
adds its own operand. The result keeps the subscript's occurrence reads. -/
def finishIndex (f : AtomSource.Frame) (text : Source) (nameAfter target : Nat) (raw : FullResult) : FullResult :=
  let closed := symbol text raw.after 41
  let item := ArrayBindings.binding f.arrays.items target
  if closed ≤ nameAfter ∨ raw.operands = maxOperands ∨ ArrayBindings.contains item raw.bounds = false then fullInvalid
  else ⟨⟨closed, readViewBounds f.arrays.items f.initials f.elaborating target raw.bounds,
    raw.operands + 1, false⟩, raw.reads⟩

def closedIndex (text : Source) (item : ArrayBindings.Binding) (v : Parsed IntegerOperand) : Option (Parsed IntegerOperand) :=
  let closed := symbol text v.after 41
  if closed = 0 then none else some (v.unary (.indexed item.viewDescriptor) closed)

private theorem empty_index (f : AtomSource.Frame) (text : Source) (nameAfter target : Nat) :
    finishIndex f text nameAfter target fullInvalid = fullInvalid := by
  simp [finishIndex, fullInvalid, invalid, symbol, skip]

theorem index_value (f : AtomSource.Frame) (text : Source) (origin : ReadEffects.Context)
    (bodies : Bodies) (flow : Flow) (base : Integer.Ranges)
    (scalars : flow.scalars = projectRanges f.arrays.items f.initials f.elaborating base)
    (metadata : ArrayBindings.ValidTable text f.arrays)
    (cells : ∀ slot, 0 < slot → slot ≤ ArrayBindings.maxElements → (f.initials slot).Bounded)
    (nameAfter target : Nat) (member : ArrayBindings.binding f.arrays.items target ∈ f.arrays.items)
    (kind : (ArrayBindings.binding f.arrays.items target).isBoolean = false)
    (v : Parsed IntegerOperand) (advance : nameAfter < v.after) (bound : v.after ≤ text.length + 1) :
    finishIndex f text nameAfter target (integerResult origin bodies flow (some v)) =
      integerResult origin bodies flow (closedIndex text (ArrayBindings.binding f.arrays.items target) v) := by
  let item := ArrayBindings.binding f.arrays.items target
  let check := checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies
  have positive : v.after ≠ 0 := by omega
  have closing : symbol text v.after 41 ≠ 0 → nameAfter < symbol text v.after 41 :=
    fun found => Nat.lt_trans advance (symbol_bounds bound found).1
  by_cases missing : symbol text v.after 41 = 0
  · simp only [closedIndex, missing, ↓reduceIte, integerResult, positive, false_or]
    split
    · exact empty_index ..
    · split
      · exact empty_index ..
      · simp [finishIndex, missing]
  · have progressed := Nat.not_le.mpr (closing missing)
    simp only [closedIndex, missing, ↓reduceIte]
    change finishIndex f text nameAfter target (integerResult origin bodies flow (some v)) =
      integerResult origin bodies flow (some (v.unary (.indexed item.viewDescriptor) (symbol text v.after 41)))
    by_cases big : maxOperands < v.value.term.readCount
    · have overflow : maxOperands < v.value.term.readCount + 1 := by omega
      simp only [integerResult, Parsed.unary, IntegerOperand.readCount, positive, big, missing, overflow, or_true, ↓reduceIte]
      exact empty_index ..
    · simp only [integerResult, Parsed.unary, IntegerOperand.readCount, positive, big, missing, or_self, false_or,
        ↓reduceIte, IntegerOperand.infer]
      change finishIndex f text nameAfter target (match v.value.term.infer check flow with
        | none => fullInvalid
        | some b => ⟨⟨v.after, b, _, _⟩, _⟩) = _
      cases inferred : v.value.term.infer check flow with
      | none =>
        simp only [empty_index]
        split <;> rfl
      | some bounds =>
        simp only [Option.bind_some]
        by_cases full : v.value.term.readCount = maxOperands
        · simp only [finishIndex, full, or_true, true_or, ↓reduceIte]
          rfl
        · have room : ¬ maxOperands < v.value.term.readCount + 1 := by omega
          simp only [finishIndex, progressed, full, room, false_or, ↓reduceIte]
          cases inside : ArrayBindings.contains item bounds with
          | false =>
            have out : Integer.arrayIndexCheck item.viewDescriptor bounds = false := by
              rw [← ArrayBindings.contains_viewIndexCheck (metadata.member_valid member).2.1.1]
              exact inside
            simp only [item] at inside out ⊢
            simp [Integer.arrayReadRange, out]
          | true =>
            have hull := arrayReadRange_eq metadata f.initials member kind inside f.elaborating base cells
            rw [← scalars] at hull
            simp only [item] at inside ⊢
            simp only [hull, Bool.true_eq_false, ↓reduceIte]
            rfl

/-- The only Integer callback in this native atom is at the strict suffix
after the original opening parenthesis, in No_Elements mode with signs enabled. -/
theorem index_atom (f : AtomSource.Frame) (text : Source) (origin : ReadEffects.Context)
    (bodies : Bodies) (flow : Flow) (base : Integer.Ranges)
    (scalars : flow.scalars = projectRanges f.arrays.items f.initials f.elaborating base)
    (metadata : ArrayBindings.ValidTable text f.arrays)
    (cells : ∀ slot, 0 < slot → slot ≤ ArrayBindings.maxElements → (f.initials slot).Bounded)
    (child : AtomSource.Frame → Source → Nat → Bool → ArrayReadMode → FullResult)
    (indices : Grammar text IntegerOperand) (p nameAfter target : Nat)
    (before : p ≤ nameAfter) (within : nameAfter ≤ text.length + 1)
    (member : ArrayBindings.binding f.arrays.items target ∈ f.arrays.items)
    (reads : ∀ q, p < q → q ≤ text.length + 1 → child f text q true .noElements = integerResult origin bodies flow (indices.read q)) :
    indexAt child f text nameAfter target =
      let item := ArrayBindings.binding f.arrays.items target
      let opened := symbol text nameAfter 40
      integerResult origin bodies flow (if opened = 0 ∨ item.isBoolean then none
        else (indices.read opened).bind (closedIndex text item)) := by
  dsimp only
  rw [indexAt, ArrayAtom.denotation]
  simp only [ArrayAtom.modelCalls]
  by_cases blocked : symbol text nameAfter 40 = 0 ∨ (ArrayBindings.binding f.arrays.items target).isBoolean
  · simp only [blocked, ↓reduceIte]; rfl
  · simp only [blocked, ↓reduceIte]
    have openAt := symbol_bounds within (not_or.mp blocked).1
    have kind := Bool.eq_false_iff.mpr (not_or.mp blocked).2
    change finishIndex f text nameAfter target (child f text (symbol text nameAfter 40) true .noElements) = _
    rw [reads _ (Nat.lt_of_le_of_lt before openAt.1) openAt.2]
    cases parsed : indices.read (symbol text nameAfter 40) with
    | none => exact empty_index ..
    | some v =>
      have span := indices.bounds openAt.2 ((indices.recognizes openAt.2).mp parsed)
      exact index_value f text origin bodies flow base scalars metadata cells nameAfter target member kind v
        (Nat.lt_trans openAt.1 span.1) span.2

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
