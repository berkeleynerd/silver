module

public import Silver.ScalarInitializerPackageNoCallsScope
public import Silver.ScalarInitializerPackageNoCallsAtom
public import Silver.ProcedureNameQualified

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open Occurrence Occurrence.Mixed Compose Predicate PackageBindings

private theorem qualified_absent {text : Source} {names : BooleanBindings.Environment}
    (bare : BareFlags names) (ref : QualifiedNames.Reference) (qualified : ref.qualifierFirst ≠ 0) :
    BooleanBindings.lookup text names ref.first ref.after ref.qualifierFirst ref.qualifierAfter = 0 := by
  let slot := BooleanBindings.lookup text names ref.first ref.after ref.qualifierFirst ref.qualifierAfter
  change slot = 0
  apply Classical.byContradiction
  intro positive
  have fits : slot ≤ names.length :=
    BooleanBindings.lookup_bound text names ref.first ref.after ref.qualifierFirst ref.qualifierAfter
  have inside : slot - 1 < names.length := by omega
  have member : BooleanBindings.binding names slot ∈ names := by
    simp only [BooleanBindings.binding, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]
    exact List.getElem_mem ..
  have matched := booleanLookupFrom_qualifier (text := text) (names := names) (first := ref.first)
    (after := ref.after) (count := names.length) (qualifierFirst := ref.qualifierFirst)
    (qualifierAfter := ref.qualifierAfter) (index := slot) rfl positive
  simp [QualifiedNames.qualifierMatches, qualified, bare _ member] at matched

private theorem successful_head {text : Source} {c : ParseContext} {p : Nat} (rows : BareFlags c.booleanNames)
    (found : booleanAtomAfter text c p ≠ 0) :
    let r := ScalarExpression.readReference text p
    r.after ≠ 0 ∧ r.qualifierFirst = 0 ∧
      ¬ (c.maskFirst ≠ 0 ∧ Named.equalName text c.maskFirst c.maskAfter r.first r.after = true) := by
  dsimp only
  unfold booleanAtomAfter at found
  dsimp only at found
  generalize ScalarExpression.readReference text p = r at found ⊢
  by_cases invalid : r.first = 0 ∨ r.after ≤ r.first
  · simp [invalid] at found
  · have present : r.after ≠ 0 := by omega
    by_cases qualified : r.qualifierFirst ≠ 0
    · simp [invalid, qualified, qualified_absent rows r qualified] at found
    · have plain : r.qualifierFirst = 0 := by omega
      refine ⟨present, plain, ?_⟩
      intro masked
      simp [invalid, plain, masked] at found

private theorem same_mask {text : Source} {name mask : NameSpan}
    (same : sameName ⟨1, text⟩ name mask = true) :
    mask.first ≠ 0 ∧ Named.equalName text mask.first mask.after name.first name.after = true := by
  obtain ⟨valid, spelling⟩ := Bool.and_eq_true_iff.mp same
  have declared := (Bool.and_eq_true_iff.mp valid).2
  have positive : 0 < mask.first := (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp declared).1).2.2.2.1
  exact ⟨Nat.ne_of_gt positive, equalName_symm spelling⟩

/-- At an original package specification/global declaration, Boolean names
are unqualified and array objects are absent. The head mask therefore agrees
with the ordinary atom check, including on rejected qualified references. -/
theorem flag_kind (file : OriginalFile) (c : ParseContext) (rows : BareFlags c.booleanNames)
    (arrays : c.arrayNames = []) (p : Nat) :
    flagKind file c noFunctions ⟨0, 0⟩ p =
      if booleanAtomAfter file.prefixBytes c p ≠ 0 then .object else .missing := by
  let r := QualifiedNames.read file.prefixBytes p
  have unused (s : NameSpan) : sameName file.text s ⟨0, 0⟩ = false := by simp [sameName, validName]
  have noArray : Mixed.arrayIndex file.prefixBytes c.arrayTable r = 0 := by
    simp [Mixed.arrayIndex, ParseContext.arrayTable, arrays, ArrayBindings.lookup, ArrayBindings.lookupFrom]
  change (if r.after = 0 ∨ sameName file.text (head r) ⟨0, 0⟩ ∨ sameName file.text (head r) ⟨c.maskFirst, c.maskAfter⟩
    then .missing else if booleanAtomAfter file.prefixBytes c p ≠ 0 then .object
    else if r.qualifierFirst = 0 ∧ Mixed.arrayIndex file.prefixBytes c.arrayTable r ≠ 0 then .component
    else FlagKind.missing) = _
  by_cases found : booleanAtomAfter file.prefixBytes c p ≠ 0
  · obtain ⟨present, bare, unmasked⟩ := successful_head rows found
    change r.after ≠ 0 at present
    change r.qualifierFirst = 0 at bare
    change ¬ (c.maskFirst ≠ 0 ∧ Named.equalName file.prefixBytes c.maskFirst c.maskAfter r.first r.after = true) at unmasked
    have allowed : ¬ sameName file.text ⟨r.first, r.after⟩ ⟨c.maskFirst, c.maskAfter⟩ = true :=
      fun hit => unmasked (same_mask hit)
    simp [present, bare, head, unused, allowed, found]
  · simp only [found, ↓reduceIte]
    split
    · rfl
    · change (if r.qualifierFirst = 0 ∧ Mixed.arrayIndex file.prefixBytes c.arrayTable r ≠ 0 then _ else _) = _
      simp [noArray]

theorem flag_leaves (file : OriginalFile) (c : ParseContext) (rows : BareFlags c.booleanNames)
    (arrays : c.arrayNames = []) (facts mode args indices p) :
    (flagLeaves file c noFunctions ⟨0, 0⟩ facts mode args indices).read p = (ordinaryFlags file.prefixBytes c).read p := by
  change (flagGrammar file c noFunctions ⟨0, 0⟩ facts mode args indices (flagKind file c noFunctions ⟨0, 0⟩ p)).read p = _
  rw [flag_kind file c rows arrays]
  split
  · rfl
  · rename_i absent
    simp [flagGrammar, emptyGrammar, ordinaryFlags, absent]

/-- The policy mask is independent of the context mask. The no-user-call leaf
checks the head of the same qualified reference at any original cursor. -/
theorem flag_leaves_mask (file : OriginalFile) (c : ParseContext) (rows : BareFlags c.booleanNames)
    (arrays : c.arrayNames = []) (mask : NameSpan) (facts mode args indices p) :
    (flagLeaves file c noFunctions mask facts mode args indices).read p =
      if sameName file.text (operandName file.prefixBytes p) mask then none
      else (ordinaryFlags file.prefixBytes c).read p := by
  let ref := QualifiedNames.read file.prefixBytes p
  let name := operandName file.prefixBytes p
  have kind (policy : NameSpan) : flagKind file c noFunctions policy p =
      if ref.after = 0 ∨ sameName file.text name policy ∨ sameName file.text name ⟨c.maskFirst, c.maskAfter⟩
      then .missing else if booleanAtomAfter file.prefixBytes c p ≠ 0 then .object
      else if ref.qualifierFirst = 0 ∧ Mixed.arrayIndex file.prefixBytes c.arrayTable ref ≠ 0 then .component
      else .missing := rfl
  have empty : sameName file.text name {} = false := by simp [sameName, validName]
  by_cases masked : sameName file.text (operandName file.prefixBytes p) mask = true
  · have missing : flagKind file c noFunctions mask p = .missing := by
      rw [kind]
      simp only [name, masked, or_true, true_or, ↓reduceIte]
    simp only [masked, ↓reduceIte]
    change (flagGrammar file c noFunctions mask facts mode args indices (flagKind file c noFunctions mask p)).read p = none
    rw [missing]
    rfl
  · have unmasked : sameName file.text (operandName file.prefixBytes p) mask = false :=
      Bool.eq_false_iff.mpr masked
    have same : flagKind file c noFunctions mask p = flagKind file c noFunctions {} p := by
      simp only [kind, show sameName file.text name mask = false from unmasked, empty]
    simp only [unmasked, Bool.false_eq_true, ↓reduceIte]
    change (flagGrammar file c noFunctions mask facts mode args indices (flagKind file c noFunctions mask p)).read p = _
    rw [same, flag_kind file c rows arrays]
    split
    · rfl
    · rename_i absent
      simp [flagGrammar, emptyGrammar, ordinaryFlags, absent]

end Silver.ScalarFunctions.Initializers.PackageNoCalls
