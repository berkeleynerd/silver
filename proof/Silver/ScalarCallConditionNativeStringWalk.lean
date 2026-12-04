module

public import Silver.ScalarCallConditionNativeStringGeometry
public import Silver.ScalarOutputEmbeddedText

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.StringWalk
open Compose Initializers NativeText StringReader ScalarReadEffects
open ScalarExpression (SymbolAt)

/-- A live scanner state at an original token boundary. The reads and all
prefix fields pass through delimiters at every parenthesis depth. -/
def state (s : Fields) (p depth : Nat) (need : Bool) (reads : ReadEffect) : Scan :=
  ⟨{s.state with position := p, depth := depth, needOperand := need}, reads⟩

private theorem follow {text e read} {s next : Scan} (awake : s.position ≠ 0) (running : s.complete = false)
    (same : step text e read s = next) (live : next.complete = false) (later : s.position < next.position)
    (bounded : next.position ≤ text.length + 1) : tail text e read s = tail text e read next := by
  have positive : next.position ≠ 0 := by omega
  have measure : text.length + 1 - next.position < text.length + 1 - s.position := by omega
  rw [tail]
  simp [awake, running, same, positive, live, measure]

/-- The opening parenthesis consumes input, with the same accumulated fields. -/
theorem opened {text e read s p q d rd} (token : SymbolAt text p 40 q) (bound : p ≤ text.length + 1) :
    tail text e read (state s p d true rd) = tail text e read (state s q (d+1) true rd) := by
  have span := symbol_extent bound token
  have has : fixedAfter text p "(" false = q := ImageAtom.fixed_of_symbol (by decide) (by decide) token
  have alive : p ≠ 0 := by rintro rfl; exact token.1 rfl
  have nz : q ≠ 0 := by omega
  apply follow alive rfl _ rfl span.1 span.2
  simp [NativeText.step, state, choose, Fields.state, alive, has, nz, Action.update, Action.effect]

theorem joined {text e read s p q d rd} (token : SymbolAt text p 38 q) (bound : p ≤ text.length + 1) :
    tail text e read (state s p d false rd) = tail text e read (state s q d true rd) := by
  have span := symbol_extent bound token
  have has : fixedAfter text p "&" false = q := ImageAtom.fixed_of_symbol (by decide) (by decide) token
  have alive : p ≠ 0 := by rintro rfl; exact token.1 rfl
  have nz : q ≠ 0 := by omega
  apply follow alive rfl _ rfl span.1 span.2
  simp [NativeText.step, state, choose, Fields.state, alive, has, nz, Action.update, Action.effect]

theorem closed {text e read s p q d rd} (token : SymbolAt text p 41 q) (bound : p ≤ text.length + 1) :
    tail text e read (state s p (d+1) false rd) = tail text e read (state s q d false rd) := by
  have span := symbol_extent bound token
  have has : fixedAfter text p ")" false = q := ImageAtom.fixed_of_symbol (by decide) (by decide) token
  have alive : p ≠ 0 := by rintro rfl; exact token.1 rfl
  have nz : q ≠ 0 := by omega
  have noAmp : fixedAfter text p "&" false = 0 := by
    apply Classical.byContradiction
    intro present
    have amp : SymbolAt text p 38 _ := OutputStatement.symbol_of_fixed (by decide) (by decide) bound rfl present
    have a := amp.2.2.1
    have b := token.2.2.1
    omega
  apply follow alive rfl _ rfl span.1 span.2
  simp [NativeText.step, state, choose, Fields.state, alive, noAmp, has, nz, Action.update, Action.effect]

/-- A denied step returns the physical invalid result regardless of the
remaining source. The positive branch consumes precisely the written leaf. -/
theorem operand {text e read s p d rd} (alive : p ≠ 0) (noOpen : fixedAfter text p "(" false = 0)
    (later : p < (read p : Atom).after) (bound : (read p).after ≤ text.length + 1) :
    let raw := read p
    let beginAt := state s p d true rd
    (s.admits e raw.toValueResult →
      tail text e read beginAt = tail text e read (state (s.append e raw.toValueResult) raw.after d false (unionReads rd raw.reads))) ∧
      (¬s.admits e raw.toValueResult → tail text e read beginAt = invalid) := by
  let x := (read p).toValueResult
  let reject := x.after = 0 ∨ x.operands > maxExpressionOperands - s.operands ∨
    (e = true ∧ s.length.dynamicCount = 0 ∧ x.dynamicSeen = false ∧
      ((concatenatedFirst s.state x).isEmpty = true ∨ (concatenatedLast s.state x).isEmpty = true)) ∨
    x.staticLength > maxSourceLength - s.length.staticLength ∨ x.minimumLength > maxSourceLength - s.length.minimumLength
  letI : Decidable reject := inferInstanceAs (Decidable (_ ∨ _))
  have chosen : choose text e (state s p d true rd).toExpressionState x = (if reject then .invalid else .operand) := by
    simp only [choose, state, Fields.state, alive, noOpen, ne_self_iff_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  constructor
  · intro allowed
    have ok : ¬reject := allowed
    rw [ite_eq_right ok] at chosen
    apply follow alive rfl _ rfl later bound
    change (⟨(choose text e _ x).update e _ x, (choose text e _ x).effect rd (read p).reads⟩ : Scan) = _
    rw [chosen]
    rfl
  · intro denied
    have bad : reject := Classical.not_not.mp denied
    rw [ite_eq_left bad] at chosen
    have failed : step text e read (state s p d true rd) = ⟨invalidExpressionState, noReads⟩ := by
      change (⟨(choose text e _ x).update e _ x, (choose text e _ x).effect rd (read p).reads⟩ : Scan) = _
      rw [chosen]
      rfl
    rw [tail]
    change (if p = 0 then _ else if false = true then _ else _) = _
    simp [alive, failed, invalidExpressionState]

theorem finished {text e read s p rd} (alive : p ≠ 0) (stop : fixedAfter text p "&" false = 0) :
    tail text e read (state s p 0 false rd) = (state s p 0 false rd).result := by
  rw [tail]
  simp [state, NativeText.step, choose, alive, Fields.state, stop, Action.update, Action.effect, Scan.result, ExpressionState.result]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.StringWalk
