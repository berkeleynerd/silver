module

public import Silver.ScalarCallMixedPrimaries
public import Silver.ScalarCallMixedComponents

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open PackageBindings ScalarExpression ScalarExpression.Native OutputReader

/-- Every scalar array query has one bare unmasked prefix, a real apostrophe,
and no scalar binding shadowing the prefix. -/
theorem attribute_guards {text : Source} {names : ScalarExpression.Environment} {arrays : ArrayBindings.Table}
    {p : Nat} {mask : NameSpan} {q : ArrayAttributes.ParsedQuery}
    (found : ArrayAttributes.parse text p names arrays mask.first mask.after false = some q) :
    let r := QualifiedNames.read text p
    ¬ (skip text p = 0 ∨ text.length < skip text p) ∧ r.after ≠ 0 ∧ r.qualifierFirst = 0 ∧
      QualifiedNames.masked text r mask.first mask.after = false ∧
      ScalarExpression.lookup text names r.first r.after r.qualifierFirst r.qualifierAfter = 0 ∧ symbol text r.after 39 ≠ 0 := by
  cases ArrayAttributes.at_iff.mpr found with
  | read positive name free visible _ tick _ _ _ =>
    have bounds := Named.identifier_bounds name
    have bare := reference_before_symbol positive name tick (by decide)
    rw [show readReference text (skip text p) = QualifiedNames.read text p from QualifiedNames.read_skipped ..] at bare
    dsimp only
    rw [bare]
    refine ⟨by omega, by dsimp; omega, rfl, ?_, free, ?_⟩
    · simpa only [QualifiedNames.masked, ↓reduceIte, Bool.and_eq_false_imp, decide_eq_true_eq] using
        (show mask.first ≠ 0 → Named.equalName text mask.first mask.after (skip text p) _ = false from
          fun present => Bool.eq_false_iff.mpr (fun equal => visible ⟨present, equal⟩))
    · have t := symbolAt_iff.mp tick
      exact t.1 ▸ t.2

private theorem invalid_mask (text : Source) {mask : NameSpan} (v : ValidMask text mask.first mask.after) :
    QualifiedNames.masked text {} mask.first mask.after = false := by
  rcases v with zero | active
  · simp [QualifiedNames.masked, zero.1]
  · have notZero : mask.after - mask.first ≠ 0 := by omega
    simp [QualifiedNames.masked, Named.equalName, notZero]

private theorem ordinary_syntax (text : Source) (names : ScalarExpression.Environment) (mask : NameSpan)
    (p : Nat) (bound : p ≤ text.length + 1) :
    ScalarExpression.atom text p names mask.first mask.after false =
      let r := QualifiedNames.read text p
      let n := ScalarLiteral.read text (skip text p)
      let i := ScalarExpression.lookup text names r.first r.after r.qualifierFirst r.qualifierAfter
      if skip text p = 0 ∨ text.length < skip text p then none
      else if n.after ≠ 0 then some ⟨n.after, .literal (signedValue n.value false)⟩
      else if i = 0 ∨ QualifiedNames.masked text r mask.first mask.after then none
      else some ⟨r.after, .name i⟩ := by
  simp only [ScalarExpression.atom, show readReference text (skip text p) = QualifiedNames.read text p from QualifiedNames.read_skipped ..]
  by_cases sign : Cursor.byteAt text (skip text p) = 43 ∨ Cursor.byteAt text (skip text p) = 45
  · have absent := QualifiedNames.read_absent text p (table_nameAfter_sign_zero sign)
    have numeral : (ScalarLiteral.read text (skip text p)).after = 0 := by
      apply Classical.byContradiction
      intro parsed
      have digit := table_integer_first_digit (skip_bounds text p bound).2 parsed
      rcases sign with pos | neg <;> simp_all [ScalarLiteral.digitValue]
    simp [sign, numeral, absent, lookup_after_zero]
  · by_cases num : (ScalarLiteral.read text (skip text p)).after = 0 <;> simp [sign, num, literal]

/-- Normalize the original scalar and shape productions to the native test
order while retaining both independently supplied masks. -/
theorem object_syntax (f : AtomSource.Frame) (text : Source)
    (valid : ValidText text) (mask : ValidMask text f.maskFirst f.maskAfter)
    (contextMask : ValidMask text f.execContext.maskFirst f.execContext.maskAfter)
    (p : Nat) (bound : p ≤ text.length + 1) :
    (unmasked ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩
      (objects text f.names f.arrays ⟨f.maskFirst, f.maskAfter⟩)).read p =
      let l := AtomSource.physicalLocals f text p
      let n := ScalarLiteral.read text l.first
      if l.first = 0 ∨ text.length < l.first then none
      else if n.after ≠ 0 then some (scalarAtom ⟨n.after, .literal (signedValue n.value false)⟩)
      else if l.reference.after = 0 ∨ AtomSource.masks f text l.reference then none
      else if l.index ≠ 0 then some (scalarAtom ⟨l.reference.after, .name l.index⟩)
      else (ArrayAttributes.parse text p f.names f.arrays f.maskFirst f.maskAfter false).map shapeAtom := by
  let r := QualifiedNames.read text p
  let first := skip text p
  let n := ScalarLiteral.read text first
  let m : NameSpan := ⟨f.maskFirst, f.maskAfter⟩
  let c : NameSpan := ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩
  let i := ScalarExpression.lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter
  let query := ArrayAttributes.parse text p f.names f.arrays m.first m.after false
  have noQuery (bad : ∀ q, query ≠ some q) : query = none := by
    cases h : query with
    | none => rfl
    | some q => exact False.elim (bad q h)
  have source := ordinary_syntax text f.names m p bound
  dsimp only [m] at source
  simp only [unmasked, objects, extraMask, source, AtomSource.physicalLocals,
    show readReference text (skip text p) = r from QualifiedNames.read_skipped ..]
  change (if QualifiedNames.masked text r c.first c.after then none else
      match (if first = 0 ∨ text.length < first then none else if n.after ≠ 0 then some ⟨n.after, .literal (signedValue n.value false)⟩
        else if i = 0 ∨ QualifiedNames.masked text r m.first m.after then none else some ⟨r.after, .name i⟩ : Option ScalarExpression.Parsed) with
      | some v => some (scalarAtom v) | none => query.map shapeAtom) =
    (if first = 0 ∨ text.length < first then none else if n.after ≠ 0 then some (scalarAtom ⟨n.after, .literal (signedValue n.value false)⟩)
      else if r.after = 0 ∨ AtomSource.masks f text r then none
      else if i ≠ 0 then some (scalarAtom ⟨r.after, .name i⟩) else query.map shapeAtom)
  by_cases outside : first = 0 ∨ text.length < first
  · have absent := noQuery fun _ found => (attribute_guards (mask := m) found).1 outside
    simp [outside, absent]
  · by_cases number : n.after ≠ 0
    · have noRef : r = {} := QualifiedNames.read_absent text p (table_nameAfter_integer_zero (skip_bounds text p bound).2 number)
      simp [outside, number, noRef, invalid_mask text (mask := c) contextMask]
    · simp only [outside, number, ↓reduceIte]
      by_cases unnamed : r.after = 0
      · have zero : i = 0 := by
          change ScalarExpression.lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter = 0
          rw [unnamed]
          exact lookup_after_zero text f.names r.first r.qualifierFirst r.qualifierAfter
        have absent := noQuery fun _ found => (attribute_guards (mask := m) found).2.1 unnamed
        simp [unnamed, zero, absent]
      · have both : AtomSource.masks f text r =
            (QualifiedNames.masked text r m.first m.after || QualifiedNames.masked text r c.first c.after) := by
          unfold AtomSource.masks
          rw [AtomSource.headMask valid mask unnamed, AtomSource.headMask valid contextMask unnamed]
        by_cases hidden : QualifiedNames.masked text r m.first m.after = true
        · have absent := noQuery fun _ found => by
            have visible := (attribute_guards (mask := m) found).2.2.2.1
            rw [hidden] at visible
            contradiction
          simp [unnamed, both, hidden, absent]
        · cases extra : QualifiedNames.masked text r c.first c.after <;> by_cases zero : i = 0 <;>
            simp [unnamed, both, Bool.eq_false_iff.mpr hidden, extra, zero]

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
