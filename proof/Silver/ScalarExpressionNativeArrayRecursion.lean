module

public import Silver.ScalarExpressionNativeArrayAtoms

@[expose] public section

namespace Silver.ScalarExpression.Native

set_option linter.unusedSimpArgs false

theorem arraysReadFuel_nil (fuel : Nat) (text : Source) (position : Nat) (names : Environment)
    (maskFirst maskAfter : Nat) (allowSign : Bool) (initials : ArrayBindings.Initials) (elaborating : Bool) :
    arraysReadFuel fuel text position names maskFirst maskAfter allowSign [] initials elaborating =
      readFuel fuel text position names maskFirst maskAfter allowSign := by
  cases fuel <;> rfl

theorem arraysReadFuel_nonempty {arrays : ArrayBindings.Metadata} (nonempty : arrays ≠ [])
    (fuel : Nat) (text : Source) (position : Nat) (names : Environment)
    (maskFirst maskAfter : Nat) (allowSign : Bool) (initials : ArrayBindings.Initials) (elaborating : Bool) :
    arraysReadFuel (fuel + 1) text position names maskFirst maskAfter allowSign arrays initials elaborating =
      arraysReadStep (@arraysReadFuel fuel) text position names maskFirst maskAfter allowSign arrays initials elaborating := by
  cases arrays with
  | nil => contradiction
  | cons => rfl

theorem arraysReadFuel_nonempty_correspondence {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) {arrays : ArrayBindings.Metadata}
    (metadata : ArrayBindings.ValidMetadata text arrays) (nonempty : arrays ≠ [])
    {initials : ArrayBindings.Initials} (initialsValid : ArrayBindings.ValidInitials initials)
    (elaborating : Bool) (fuel position maskFirst maskAfter : Nat)
    (allowSign : Bool) (bound : position ≤ text.length + 1) :
    arraysReadFuel fuel text position names maskFirst maskAfter allowSign arrays initials elaborating =
      summarizeArrays names arrays initials elaborating (parseArraysFuel fuel text position names arrays maskFirst maskAfter allowSign) := by
  induction fuel generalizing position allowSign with
  | zero => rfl
  | succ fuel ih =>
      rw [arraysReadFuel_nonempty nonempty, metadata_summary]
      simp only [arraysReadStep, parseArraysFuel, Precedence.readNested]
      let scalar : Reader := fun text p names first after sign => arraysReadFuel fuel text p names first after sign
      have scalarEq : scalar = readFuel fuel := by
        funext text p names first after sign
        exact arraysReadFuel_nil ..
      apply checkedNestedStep_summary names (ArrayBindings.integerRanges arrays initials elaborating (ranges names))
        (atom := fun q => arraysAtomStep scalar text q names maskFirst maskAfter false arrays initials elaborating)
        (child := fun q => arraysReadFuel fuel text q names maskFirst maskAfter true arrays initials elaborating)
        (atomSyntax := fun q => arrayAtom fuel text q names arrays maskFirst maskAfter false)
        (childSyntax := fun q => parseArraysFuel fuel text q names arrays maskFirst maskAfter true)
        (fun _ _ b h => arrayAtom_bounds b h) (fun _ _ b h => parseArraysFuel_bounds b h) _ _ bound allowSign
      · intro q within
        rw [scalarEq]
        simpa only [metadata_summary] using
          arraysAtom_correspondence valid metadata initialsValid fuel q maskFirst maskAfter false elaborating within
      · intro q within
        simpa only [metadata_summary] using ih q true within

theorem arraysReadFuel_correspondence {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) {arrays : ArrayBindings.Metadata}
    (metadata : ArrayBindings.ValidMetadata text arrays) {initials : ArrayBindings.Initials}
    (initialsValid : ArrayBindings.ValidInitials initials) (elaborating : Bool)
    (fuel position maskFirst maskAfter : Nat) (allowSign : Bool) (bound : position ≤ text.length + 1) :
    arraysReadFuel fuel text position names maskFirst maskAfter allowSign arrays initials elaborating =
      summarizeArrays names arrays initials elaborating
        (parseWithArrays fuel text position names arrays maskFirst maskAfter allowSign) := by
  cases arrays with
  | nil =>
      rw [arraysReadFuel_nil, readFuel_correspondence valid fuel position maskFirst maskAfter allowSign bound]
      exact (summarizeArrays_nil names initials elaborating _).symm
  | cons item tail =>
      exact arraysReadFuel_nonempty_correspondence valid metadata (by simp) initialsValid
        elaborating fuel position maskFirst maskAfter allowSign bound

theorem parseWithArrays_zero (fuel : Nat) (text : Source) (names : Environment)
    (arrays : ArrayBindings.Metadata) (maskFirst maskAfter : Nat) (allowSign : Bool) :
    parseWithArrays fuel text 0 names arrays maskFirst maskAfter allowSign = none := by
  cases arrays with
  | nil => exact parseFuel_zero ..
  | cons => simp [parseWithArrays, parseArraysFuel]

theorem arraysReadFuel_eq_read {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) {arrays : ArrayBindings.Metadata}
    (metadata : ArrayBindings.ValidMetadata text arrays) {initials : ArrayBindings.Initials}
    (initialsValid : ArrayBindings.ValidInitials initials) (elaborating : Bool)
    (fuel position maskFirst maskAfter : Nat) (allowSign : Bool)
    (bound : position ≤ text.length + 1) (enough : text.length + 1 - position < fuel) :
    arraysReadFuel fuel text position names maskFirst maskAfter allowSign arrays initials elaborating =
      read text position names maskFirst maskAfter allowSign arrays initials elaborating := by
  rw [arraysReadFuel_correspondence valid metadata initialsValid elaborating fuel position maskFirst maskAfter allowSign bound,
    read_eq_summarizeArrays]
  by_cases zero : position = 0
  · subst position; simp only [parseWithArrays_zero]
  · congr 1
    cases found : parseWithArrays fuel text position names arrays maskFirst maskAfter allowSign with
    | none =>
        cases other : parseWithArrays (text.length + 1) text position names arrays maskFirst maskAfter allowSign with
        | none => rfl
        | some value =>
            have complete := parseWithArrays_complete (parseWithArrays_sound bound other) fuel bound enough
            rw [found] at complete
            cases complete
    | some value =>
        exact (parseWithArrays_complete (parseWithArrays_sound bound found) (text.length + 1) bound (by omega)).symm

theorem arraysReadFuel_large {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) {arrays : ArrayBindings.Metadata}
    (metadata : ArrayBindings.ValidMetadata text arrays) {initials : ArrayBindings.Initials}
    (initialsValid : ArrayBindings.ValidInitials initials) (elaborating : Bool)
    (fuel position maskFirst maskAfter : Nat) (allowSign : Bool)
    (bound : position ≤ text.length + 1) (large : text.length < fuel) :
    arraysReadFuel fuel text position names maskFirst maskAfter allowSign arrays initials elaborating =
      read text position names maskFirst maskAfter allowSign arrays initials elaborating := by
  by_cases zero : position = 0
  · subst position
    rw [arraysReadFuel_correspondence valid metadata initialsValid elaborating fuel 0 maskFirst maskAfter allowSign (by omega),
      read_eq_summarizeArrays]
    simp only [parseWithArrays_zero]
  · exact arraysReadFuel_eq_read valid metadata initialsValid elaborating fuel position maskFirst maskAfter allowSign bound (by omega)

theorem arraysAtomStep_nil {text : Source} {names : Environment} (valid : ValidEnvironment text names)
    (recurse : Reader) (position maskFirst maskAfter : Nat) (allowSign : Bool)
    (initials : ArrayBindings.Initials) (elaborating : Bool) :
    arraysAtomStep recurse text position names maskFirst maskAfter allowSign [] initials elaborating =
      atomResult text position names maskFirst maskAfter allowSign := by
  rw [arraysAtomStep_dispatch]
  simp only [ArrayBindings.lookup, List.length_nil, ArrayBindings.lookupFrom, true_or, or_true, ↓reduceIte]
  split
  · rfl
  · rename_i absent
    rw [atom_correspondence valid]
    cases found : atom text position names maskFirst maskAfter allowSign with
    | none => rfl
    | some value => simp [found] at absent

theorem arraysReadStep_nil {text : Source} {names : Environment} (valid : ValidEnvironment text names)
    (recurse : ArraysReader) (position maskFirst maskAfter : Nat) (allowSign : Bool)
    (initials : ArrayBindings.Initials) (elaborating : Bool) :
    arraysReadStep (@recurse) text position names maskFirst maskAfter allowSign [] initials elaborating =
      readStep (fun text position names maskFirst maskAfter allowSign =>
        recurse text position names maskFirst maskAfter allowSign [] initials elaborating)
        text position names maskFirst maskAfter allowSign := by
  unfold arraysReadStep readStep
  congr 1
  funext q
  exact arraysAtomStep_nil valid ..

theorem nameAfter_cursor_bound (text : Source) (position : Nat) : nameAfter text position ≤ text.length + 1 := by
  by_cases zero : position = 0
  · simp [nameAfter, zero]
  · by_cases failed : Named.identifierEnd text position = 0
    · simp [nameAfter, zero, failed]
    · simpa only [nameAfter, zero, ↓reduceIte] using (Named.identifierEnd_bounds text position failed).2

theorem arraysReadStep_congr {text : Source} {names : Environment}
    (left right : ArraysReader) (position maskFirst maskAfter : Nat) (allowSign : Bool)
    (arrays : ArrayBindings.Metadata) (initials : ArrayBindings.Initials) (elaborating : Bool)
    (bound : position ≤ text.length + 1)
    (same : ∀ next sign, next ≤ text.length + 1 →
      left text next names maskFirst maskAfter sign arrays initials elaborating =
        right text next names maskFirst maskAfter sign arrays initials elaborating)
    (scalarSame : ∀ next sign, next ≤ text.length + 1 →
      left text next names maskFirst maskAfter sign = right text next names maskFirst maskAfter sign) :
    arraysReadStep (@left) text position names maskFirst maskAfter allowSign arrays initials elaborating =
      arraysReadStep (@right) text position names maskFirst maskAfter allowSign arrays initials elaborating := by
  apply checkedNestedStep_congr _ (fun next within => same next true within) bound allowSign
  intro q _
  simp only [arraysAtomStep_dispatch]
  split
  · rfl
  · split
    · rfl
    · simp only [arrayAtomStep]
      split
      · rfl
      · rename_i opening
        rw [scalarSame _ true (symbol_bounds (nameAfter_cursor_bound text _) (not_or.mp opening).1).2]

theorem arrays_read_step {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) {arrays : ArrayBindings.Metadata}
    (metadata : ArrayBindings.ValidMetadata text arrays) {initials : ArrayBindings.Initials}
    (initialsValid : ArrayBindings.ValidInitials initials) (elaborating : Bool)
    (position maskFirst maskAfter : Nat) (allowSign : Bool) (bound : position ≤ text.length + 1) :
    arraysReadStep (@read) text position names maskFirst maskAfter allowSign arrays initials elaborating =
      read text position names maskFirst maskAfter allowSign arrays initials elaborating := by
  by_cases empty : arrays = []
  · subst arrays
    rw [arraysReadStep_nil valid]
    exact read_step valid position maskFirst maskAfter allowSign bound
  · have equation := arraysReadFuel_large valid metadata initialsValid elaborating
      (text.length + 2) position maskFirst maskAfter allowSign bound (by omega)
    rw [show text.length + 2 = (text.length + 1) + 1 from rfl,
      arraysReadFuel_nonempty empty] at equation
    have same := arraysReadStep_congr (text := text) (names := names) (@arraysReadFuel (text.length + 1))
      (@read) position maskFirst maskAfter allowSign arrays initials elaborating bound
      (by
        intro next sign nextBound
        exact arraysReadFuel_large valid metadata initialsValid elaborating
          _ next maskFirst maskAfter sign nextBound (by omega))
      (by
        intro next sign nextBound
        rw [arraysReadFuel_nil]
        exact readFuel_large valid _ next maskFirst maskAfter sign nextBound (by omega))
    exact same.symm.trans equation

end Silver.ScalarExpression.Native
