module

public import Silver.ScalarInitializerFlatAtom

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader
open Predicate

private theorem noElementsAt {text : Source} {names : Environment} (capacity : names.length ≤ ArrayBindings.scalarLimit)
    (table : ArrayBindings.Table) (values : ArrayBindings.Initials) (elaborating : Bool)
    (p first after : Nat) (bound : p ≤ text.length + 1) :
    tableReader text p names first after true table values elaborating .noElements =
      tableReader text p names first after true table [] false .noElements := by
  unfold tableReader ArrayGrammar.read
  cases parsed : ArrayGrammar.parseFuel (text.length + 1) text p names table first after true .noElements with
  | none => rfl
  | some v =>
    have reads := ArrayGrammar.parseFuel_noElements_readsOnly bound parsed
    exact (summarizeTable_readsOnly table values elaborating capacity reads).trans
      (summarizeTable_readsOnly table [] false capacity reads).symm

def indexAt (child : AtomSource.Frame → Source → Nat → Bool → ArrayReadMode → FullResult)
    (f : AtomSource.Frame) (text : Source) (p target : Nat) : FullResult :=
  ArrayAtom.implementation.eval (ArrayAtom.modelCalls child) f text ⟨p, target, 0, 0, fullInvalid⟩

set_option backward.dsimp.instances true

/-- On point-valued physical arrays the forwarded index call projects to the
table grammar at the original flow overlay. Its scalar bounds can be unrelated
to those in the base declaration environment. -/
theorem indexAt_singletons (child : AtomSource.Frame → Source → Nat → Bool → ArrayReadMode → FullResult)
    {f : AtomSource.Frame} {text : Source} {p target}
    (values : ArrayBindings.Initials)
    (physical : f.initials = ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton))
    (capacity : f.names.length ≤ ArrayBindings.scalarLimit) (bound : p ≤ text.length + 1)
    (index : ∀ q, p < q → q ≤ text.length + 1 →
      (child f text q true .noElements).toResult =
        FlowReader.read text q f.names f.facts f.declarationCount f.arrays f.maskFirst f.maskAfter true values f.elaborating .noElements) :
    (indexAt child f text p target).toResult =
      tableArrayAtomStep (@tableReader) text p (AtomSource.projectedNames f) f.maskFirst f.maskAfter target f.arrays values f.elaborating := by
  rw [indexAt, ArrayAtom.denotation]
  simp +instances only [ArrayAtom.modelCalls, tableArrayAtomStep, physical, ArrayBindings.InitializerCells.readViewBounds_singletons]
  split
  · rfl
  · rename_i opened
    have reach := symbol_bounds bound (not_or.mp opened).1
    have got := index _ reach.1 reach.2
    rw [FlowReader.read_projected] at got
    have namesBound : (AtomSource.projectedNames f).length ≤ ArrayBindings.scalarLimit := by
      simpa only [AtomSource.projectedNames, ScalarMetadata.readingNames_length] using capacity
    have same := got.trans (noElementsAt (names := AtomSource.projectedNames f) namesBound f.arrays values f.elaborating
      _ f.maskFirst f.maskAfter reach.2)
    rw [← same]
    split <;> rfl

namespace AtomSource

private theorem lookupProjected (f : Frame) (text : Source) (r : QualifiedNames.Reference) :
    lookup text (projectedNames f) r.first r.after r.qualifierFirst r.qualifierAfter =
      lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter :=
  ScalarMetadata.readingNames_lookup text f.names f.declarationCount (FlowReader.coveringFlow f.names f.facts)
    r.first r.after r.qualifierFirst r.qualifierAfter

private theorem staticProjected (f : Frame) {i : Nat} (positive : 0 < i) (within : i ≤ f.names.length) :
    (binding (projectedNames f) i).isStatic = (binding f.names i).isStatic := by
  rw [projectedNames, ScalarMetadata.readingNames_binding _ _ _ _ positive within, ScalarMetadata.readingBinding_static]

private theorem attributeProjected (f : Frame) (text : Source) (p : Nat) :
    ArrayAttributes.read text p (projectedNames f) f.arrays f.maskFirst f.maskAfter false =
      ArrayAttributes.read text p f.names f.arrays f.maskFirst f.maskAfter false := by
  simp only [ArrayAttributes.read, projectedNames, FlowReader.projected_attribute]

theorem atom_singletons (user child) {f : Frame} {text : Source} {p : Nat} (mode : ArrayReadMode)
    (valid : ValidText text) (mask : ValidMask text f.maskFirst f.maskAfter)
    (inert : f.execContext.maskFirst = 0 ∨ (f.execContext.maskFirst = f.maskFirst ∧ f.execContext.maskAfter = f.maskAfter))
    (role : f.catalog.role = .noUserCalls) (capacity : f.names.length ≤ ArrayBindings.scalarLimit)
    (bound : p ≤ text.length + 1) (values : ArrayBindings.Initials)
    (physical : f.initials = ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton))
    (index : ∀ q, p < q → q ≤ text.length + 1 →
      (child f text q true .noElements).toResult =
        FlowReader.read text q f.names f.facts f.declarationCount f.arrays f.maskFirst f.maskAfter true values f.elaborating .noElements) :
    (evaluate (modelCalls user (indexAt child)) f text p mode).toResult =
      tableAtomStep (@tableReader) text p (projectedNames f) f.maskFirst f.maskAfter false f.arrays values f.elaborating mode := by
  rw [noCallBranches _ _ _ _ _ _ role]
  let r := readReference text (skip text p)
  let slot := lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter
  let target := if r.qualifierFirst = 0 then ArrayBindings.lookup text f.arrays.items r.first r.after else 0
  simp +instances only [noCallAtom, tableAtomStep, ArrayAtom.projectIf, show readReference text (skip text p) = r from rfl,
    lookupProjected, show lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter = slot from rfl,
    show (if r.qualifierFirst = 0 then ArrayBindings.lookup text f.arrays.items r.first r.after else 0) = target from rfl,
    attributeProjected, Bool.not_false, ↓reduceIte, fullInvalid]
  by_cases signed : Cursor.byteAt text (skip text p) = 43 ∨ Cursor.byteAt text (skip text p) = 45
  · have absent : r = {} := (QualifiedNames.read_skipped text p).trans
      (QualifiedNames.read_absent text p (table_nameAfter_sign_zero signed))
    have noNumber : (ScalarLiteral.read text (skip text p)).after = 0 := by
      apply Classical.byContradiction
      intro parsed
      have digit := table_integer_first_digit (skip_bounds text p bound).2 parsed
      rcases signed with sign | sign <;> simp [sign, ScalarLiteral.digitValue] at digit
    simp only [signed, ↓reduceIte, noNumber, ne_eq, not_true_eq_false, absent]
  · simp only [signed, ↓reduceIte]
    by_cases unnamed : r.after = 0
    · simp only [unnamed, ↓reduceIte]
      rfl
    · have maskEq : masks f text r = QualifiedNames.masked text r f.maskFirst f.maskAfter :=
        inertMasks valid mask inert (p := skip text p) unnamed
      have name := (QualifiedNames.read_bounds text (skip text p) (skip_bounds text p bound).2).2.2.resolve_left unnamed
      have prior : p ≤ r.after := Nat.le_trans (skip_bounds text p bound).1 (Nat.le_of_lt name.1)
      have array : (indexAt child f text r.after target).toResult =
          tableArrayAtomStep (@tableReader) text r.after (projectedNames f) f.maskFirst f.maskAfter target f.arrays values f.elaborating :=
        indexAt_singletons child values physical capacity name.2
          (fun q later within => index q (Nat.lt_of_le_of_lt prior later) within)
      by_cases found : slot ≠ 0
      · have preserved := staticProjected f (Nat.pos_of_ne_zero found)
          (lookup_bound text f.names r.first r.after r.qualifierFirst r.qualifierAfter)
        simp only [unnamed, maskEq, ↓reduceIte, preserved, array] <;> rfl
      · simp only [unnamed, maskEq, found, ↓reduceIte, array] <;> rfl

end AtomSource
end Silver.ScalarExpression.Native.OutputReader
