module

public import Silver.ScalarInitializerPackageNoCallsAtom

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.AtomSource
open PackageBindings
open ScalarFunctions.Initializers.PackageNoCalls (head head_valid)

/-- Case folding preserves every character test used by Packages.Is_Identifier. -/
private theorem lowerTests (b : Nat) :
    Named.letter (lowercase b) = Named.letter b ∧
    identifierCharacter (lowercase b) = identifierCharacter b ∧
    (lowercase b = 95 ↔ b = 95) := by
  unfold lowercase
  split
  · rename_i upper
    refine ⟨Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_, by omega⟩
    · simp only [Named.letter, decide_eq_true_eq]
      omega
    · simp only [identifierCharacter, decide_eq_true_eq]
      omega
  · exact ⟨rfl, rfl, Iff.rfl⟩

private theorem lowerByte (bytes : Source) (i : Nat) :
    (bytes.map lowercase).getD i 0 = lowercase (bytes.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bytes[i]? <;> rfl

private theorem identifierLower (first : Int) (bytes : Source) :
    isIdentifier ⟨first, bytes.map lowercase⟩ = isIdentifier ⟨first, bytes⟩ := by
  simp only [isIdentifier, List.length_map, lowerByte, ne_eq, (lowerTests _).1, (lowerTests _).2.1, (lowerTests _).2.2]

private theorem sliceSpan {text : Source} {first after : Nat} (ordered : first < after) :
    ((⟨1, text⟩ : PackageBindings.Text).slice first (after - 1)).bytes = Named.span text first after := by
  have offset : ((first : Int) - 1).toNat = first - 1 := by omega
  have length : after - 1 + 1 - first = after - first := by omega
  simp only [ApplicationUnits.Native.SourceValue.slice, Named.span, Cursor.remaining, offset, length]

/-- A bounded span with the same folded spelling as a valid original name is
itself an identifier, including its initial character and underscore rules. -/
theorem validOfEqual {text : Source} {left right : NameSpan}
    (leftBounds : 0 < left.first ∧ left.first < left.after ∧ left.after ≤ text.length + 1)
    (rightValid : validName ⟨1, text⟩ right = true)
    (equal : Named.equalName text left.first left.after right.first right.after = true) :
    validName ⟨1, text⟩ left = true := by
  obtain ⟨rightBounds, ident⟩ := Bool.and_eq_true_iff.mp rightValid
  have rightB := decide_eq_true_eq.mp rightBounds
  have canonical := (Named.equalName_iff text _ _ _ _ leftBounds.1 (Nat.le_of_lt leftBounds.2.1) leftBounds.2.2
    rightB.2.2.2.1 (Nat.le_of_lt rightB.2.2.2.2.1) rightB.2.2.2.2.2).mp equal
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl, rightB.2.1, rightB.2.2.1, leftBounds⟩, ?_⟩
  change isIdentifier ⟨left.first, ((⟨1, text⟩ : PackageBindings.Text).slice left.first (left.after - 1)).bytes⟩ = true
  change isIdentifier ⟨right.first, ((⟨1, text⟩ : PackageBindings.Text).slice right.first (right.after - 1)).bytes⟩ = true at ident
  rw [sliceSpan leftBounds.2.1, ← identifierLower]
  rw [sliceSpan rightB.2.2.2.2.1, ← identifierLower] at ident
  change isIdentifier ⟨left.first, Named.canonicalName text left.first left.after⟩ = true
  rw [canonical]
  exact ident

/-- Read_Atom permits an arbitrary Valid_Name_State as its first mask. Its
spelling matches a parsed reference exactly when Packages.Same_Name does. -/
theorem headMask {text : Source} (valid : ValidText text) {first after p : Nat}
    (mask : ValidMask text first after) (present : (QualifiedNames.read text p).after ≠ 0) :
    sameName ⟨1, text⟩ ⟨first, after⟩ (head (QualifiedNames.read text p)) =
      QualifiedNames.masked text (QualifiedNames.read text p) first after := by
  let r := QualifiedNames.read text p
  let h := head r
  have named : validName ⟨1, text⟩ h = true := head_valid valid present
  have projected : QualifiedNames.masked text r first after =
      (decide (first ≠ 0) && Named.equalName text first after h.first h.after) := by
    dsimp only [h, head, QualifiedNames.masked]
    split <;> rfl
  change sameName ⟨1, text⟩ ⟨first, after⟩ h = _
  rw [projected]
  rcases mask with ⟨rfl, rfl⟩ | bounded
  · simp [sameName, validName]
  · have positive := Nat.ne_of_gt bounded.1
    by_cases equal : Named.equalName text first after h.first h.after = true
    · simp only [sameName, validOfEqual (left := ⟨first, after⟩) bounded named equal, named, positive, equal, Bool.and_self, ne_eq, not_false_eq_true, decide_true]
    · have different : Named.equalName text first after h.first h.after = false := by simpa using equal
      simp only [sameName, different, Bool.and_false]

end Silver.ScalarExpression.Native.OutputReader.AtomSource
