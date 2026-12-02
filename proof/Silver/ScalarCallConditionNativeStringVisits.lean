module

public import Silver.ScalarCallConditionNativeStringLeaf
public import Silver.ScalarCallConditionNativeStringWalk
public import Silver.ScalarInitializerStringOrdered

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.StringWalk
open Compose Initializers Integer NativeText StringReader Predicate ScalarReadEffects

/-- The next physical position after a source expression may still be
inside a group or followed by an ampersand. A prefix failure, by contrast,
returns the native invalid result immediately, whatever follows it. -/
inductive Visit (text : Source) (e : Bool) (read : Nat → Atom) (s : Fields) (rd : ReadEffect)
    (p after depth cost : Nat) (size : LengthSummary) (expected : Option TextEstimate) : Prop
  | rejected : e = true → expected = none → tail text e read (state s p depth true rd) = NativeText.invalid →
      Visit text e read s rd p after depth cost size expected
  | readTo (out : Fields) (reads : ReadEffect) : out.length = s.length.add size → out.operands = s.operands + cost →
      (e = true → expected = some (prefixEstimate out)) →
      tail text e read (state s p depth true rd) = tail text e read (state out after depth false reads) →
      Visit text e read s rd p after depth cost size expected

theorem cost_positive (term : TextTerm) : 0 < textOperandCount term := by
  induction term <;> simp [textOperandCount] <;> omega

/-- Only a geometry rejection can stop an otherwise well-formed source
leaf with space for its operands and lengths. All three ordinary budgets
are checked on the actual incoming prefix. -/
theorem leaf_visit {text : Source} (e : Bool) (read : Nat → Atom) (s : Fields) (rd : ReadEffect) (depth : Nat)
    {names caller checker flow p after term estimate} (alive : p ≠ 0) (later : p < after) (bound : after ≤ text.length + 1)
    (leaf : StringLeaf.Reading text names caller checker flow p after term (read p) estimate)
    (charge : s.operands = 0 → s.length.staticLength = 0)
    (count : s.operands + textOperandCount term ≤ maxExpressionOperands)
    (static : s.length.staticLength + estimate.length.staticLength ≤ maxSourceLength)
    (minimum : s.length.minimumLength + estimate.length.minimumLength ≤ maxSourceLength) :
    Visit text e read s rd p after depth (textOperandCount term) estimate.length
      (StringPrefixes.scan names caller checker flow term (prefixEstimate s)) := by
  let raw := (read p).toValueResult
  have native := operand (e := e) (s := s) (rd := rd) (d := depth) alive leaf.noOpen (leaf.cursor ▸ later) (leaf.cursor ▸ bound)
  have fields := extend_native s raw estimate charge leaf.shape
  have cost : raw.operands = textOperandCount term := leaf.operands
  have size : estimate.length = raw.lengthSummary := leaf.shape.length
  by_cases rejected : e = true ∧ geometryRejected s raw
  · have denied : ¬s.admits e raw := fun ok => ok (Or.inr (Or.inr (Or.inl rejected)))
    exact .rejected rejected.1 ((leaf.scan _).trans (fields.trans (ite_eq_left rejected.2))) (native.2 denied)
  · have allowed : s.admits e raw := by
      intro bad
      rcases bad with zero | full | geometry | tooLong | tooShort
      · have cursor : raw.after = after := leaf.cursor
        omega
      · omega
      · exact rejected geometry
      · rw [size] at static
        change s.length.staticLength + raw.staticLength ≤ maxSourceLength at static
        omega
      · rw [size] at minimum
        change s.length.minimumLength + raw.minimumLength ≤ maxSourceLength at minimum
        omega
    refine .readTo (s.append e raw) (unionReads rd (read p).reads) ?_ ?_ ?_ ?_
    · rw [size]; rfl
    · change s.operands + raw.operands = s.operands + _
      rw [cost]
    · rintro rfl
      rw [leaf.scan, fields, ite_eq_right (fun no => rejected ⟨rfl,no⟩)]
    · rw [← leaf.cursor]
      exact native.1 allowed

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.StringWalk
