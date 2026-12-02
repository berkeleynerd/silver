module

public import Silver.ScalarCallIntegerFullAtomsSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open PackageBindings ScalarExpression ScalarExpression.Native OutputReader

def blockedIndex (f : AtomSource.Frame) (l : AtomSource.Locals) (mode : ArrayReadMode) : Prop :=
  l.target = 0 ∨ mode = .noElements ∨ (mode = .mutableElements ∧ (ArrayBindings.binding f.arrays.items l.target).mutable = false)

instance (f : AtomSource.Frame) (l : AtomSource.Locals) (mode : ArrayReadMode) : Decidable (blockedIndex f l mode) := by
  unfold blockedIndex
  infer_instance

theorem head_syntax (f : AtomSource.Frame) (text : Source) (mode : ArrayReadMode)
    (valid : ValidText text) (mask : ValidMask text f.maskFirst f.maskAfter)
    (contextMask : ValidMask text f.execContext.maskFirst f.execContext.maskAfter)
    {p : Nat} (bound : p ≤ text.length + 1) :
    readArrayHead text f.names f.arrays ⟨f.maskFirst, f.maskAfter⟩ ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ mode p false =
      let l := AtomSource.physicalLocals f text p
      let item := ArrayBindings.binding f.arrays.items l.target
      let opened := symbol text l.reference.after 40
      if l.reference.after ≠ 0 ∧ AtomSource.masks f text l.reference = false ∧ l.index = 0 ∧ l.reference.qualifierFirst = 0 ∧
        ¬blockedIndex f l mode ∧ ¬(opened = 0 ∨ item.isBoolean) then some (ArrayHead.mk opened item) else none := by
  let r := QualifiedNames.read text p
  let l := AtomSource.physicalLocals f text p
  let target := arrayIndex text f.arrays r
  let item := ArrayBindings.binding f.arrays.items target
  let opened := symbol text r.after 40
  let m : NameSpan := ⟨f.maskFirst, f.maskAfter⟩
  let c : NameSpan := ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩
  have spelling : l.reference = r := QualifiedNames.read_skipped ..
  have index : l.index = ScalarExpression.lookup text f.names r.first r.after r.qualifierFirst r.qualifierAfter := by
    simp only [l, AtomSource.physicalLocals, show readReference text (skip text p) = r from QualifiedNames.read_skipped ..]
  change (if arrayAllowed text f.names f.arrays m c mode r false ∧ opened ≠ 0 then some (ArrayHead.mk opened item) else none) =
    if l.reference.after ≠ 0 ∧ AtomSource.masks f text l.reference = false ∧ l.index = 0 ∧ l.reference.qualifierFirst = 0 ∧
      ¬blockedIndex f l mode ∧ ¬(symbol text l.reference.after 40 = 0 ∨ (ArrayBindings.binding f.arrays.items l.target).isBoolean)
      then some (ArrayHead.mk (symbol text l.reference.after 40) (ArrayBindings.binding f.arrays.items l.target)) else none
  rw [spelling, index]
  by_cases named : r.after = 0
  · simp [arrayAllowed, named]
  by_cases bare : r.qualifierFirst = 0
  · have noQualifier : r.qualifierAfter = 0 := by
      rcases (QualifiedNames.read_bounds text p bound).2.1 with empty | active
      · exact empty.2
      · change 0 < r.qualifierFirst ∧ _ at active
        omega
    have targetEq : l.target = target := by
      simp only [l, AtomSource.physicalLocals, show readReference text (skip text p) = r from QualifiedNames.read_skipped ..,
        bare, ↓reduceIte, target, arrayIndex]
    have both : AtomSource.masks f text r = (QualifiedNames.masked text r m.first m.after || QualifiedNames.masked text r c.first c.after) := by
      unfold AtomSource.masks
      rw [AtomSource.headMask valid mask named, AtomSource.headMask valid contextMask named]
    have mutability : (mode = .mutableElements → item.mutable = true) ↔ ¬ (mode = .mutableElements ∧ item.mutable = false) := by
      cases mutable : item.mutable <;> simp
    simp only [arrayAllowed, bare, noQualifier, true_and, targetEq, blockedIndex, both,
      Bool.or_eq_false_iff, not_or, Bool.not_eq_true]
    change (if (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _ then some (ArrayHead.mk opened item) else none) = _
    congr 1 <;> first | rfl | apply propext <;> grind
  · simp [arrayAllowed, bare]

theorem no_open_at_attribute {text : Source} {q : Nat} (tick : symbol text q 39 ≠ 0) :
    symbol text q 40 = 0 := by
  have t := (symbolAt_iff.mpr ⟨rfl, tick⟩).2.2.1
  simp [symbol, t]

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
