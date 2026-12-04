module

public import Silver.ScalarExpressionNativeTableDispatch
public import Silver.ScalarExpressionNativeTypes
public import Silver.ScalarArrayGrammarSyntax

@[expose] public section

namespace Silver.ScalarExpression.Native

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def tableReadFuel : Nat → TableReader
  | 0 => fun _ _ _ _ _ _ _ _ _ _ => invalid
  | fuel + 1 => fun text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads =>
      tableReadStep (@tableReadFuel fuel) text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads

theorem tableReadFuel_correspondence {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) {arrays : ArrayBindings.Table}
    (metadata : ArrayBindings.ValidTable text arrays)
    {initials : ArrayBindings.Initials} (initialsValid : ArrayBindings.ValidInitials initials)
    (elaborating : Bool) (fuel position maskFirst maskAfter : Nat)
    (allowSign : Bool) (arrayReads : ArrayReadMode) (bound : position ≤ text.length + 1) :
    tableReadFuel fuel text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads =
      ArrayGrammar.summarize names arrays initials elaborating (ArrayGrammar.parseFuel fuel text position names arrays maskFirst maskAfter allowSign arrayReads) := by
  induction fuel generalizing position allowSign arrayReads initials elaborating with
  | zero => rfl
  | succ fuel ih =>
      let syntaxChild := fun (mode : ArrayReadMode) q =>
        ArrayGrammar.parseFuel fuel text q names arrays maskFirst maskAfter true mode
      let syntaxAtom := ArrayGrammar.tableAtom text names arrays maskFirst maskAfter syntaxChild arrayReads
      have children (mode : ArrayReadMode) : Precedence.SourceBounds text (fun q v => syntaxChild mode q = some v) :=
        fun _ _ b h => ArrayGrammar.parseFuel_bounds b h
      let nativeAtom := fun q =>
        let first := skip text q
        if first = 0 ∨ first > text.length then invalid else
          tableAtomStep (@tableReadFuel fuel) text first names maskFirst maskAfter false arrays initials elaborating arrayReads
      rw [table_summary]
      simp only [tableReadFuel, tableReadStep, ArrayGrammar.parseFuel, Precedence.readNested]
      apply checkedNestedStep_summary names (ArrayBindings.viewRanges arrays.items initials elaborating (ranges names))
        (atom := nativeAtom)
        (child := fun q => tableReadFuel fuel text q names maskFirst maskAfter true arrays initials elaborating arrayReads)
        (atomSyntax := syntaxAtom) (childSyntax := syntaxChild arrayReads)
        (ArrayGrammar.tableAtom_bounds children arrayReads) (children arrayReads) _ _ bound allowSign
      · intro q within
        dsimp only
        rw [← table_summary]
        unfold nativeAtom syntaxAtom ArrayGrammar.tableAtom
        dsimp only
        split
        · rfl
        · rename_i good
          exact tableAtomStep_correspondence valid metadata initialsValid fuel (skip text q)
            maskFirst maskAfter false elaborating arrayReads (by omega) (by omega)
            (table_skip_idempotent text q) (@tableReadFuel fuel)
            (fun next _ b => ih (by simp [ArrayBindings.ValidInitials]) false next true .noElements b)
      · intro q within
        simpa only [table_summary] using ih initialsValid elaborating q true arrayReads within

theorem tableReadFuel_eq_read {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) {arrays : ArrayBindings.Table}
    (metadata : ArrayBindings.ValidTable text arrays) {initials : ArrayBindings.Initials}
    (initialsValid : ArrayBindings.ValidInitials initials) (elaborating : Bool)
    (fuel position maskFirst maskAfter : Nat) (allowSign : Bool) (arrayReads : ArrayReadMode)
    (bound : position ≤ text.length + 1) (enough : text.length + 1 - position < fuel) :
    tableReadFuel fuel text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads =
      ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads := by
  rw [tableReadFuel_correspondence valid metadata initialsValid elaborating fuel position maskFirst maskAfter allowSign arrayReads bound]
  unfold ArrayGrammar.read
  by_cases zero : position = 0
  · subst position
    simp [ArrayGrammar.parseFuel_zero, ArrayGrammar.summarize]
  · congr 1
    cases found : ArrayGrammar.parseFuel fuel text position names arrays maskFirst maskAfter allowSign arrayReads with
    | none =>
        cases other : ArrayGrammar.parseFuel (text.length + 1) text position names arrays maskFirst maskAfter allowSign arrayReads with
        | none => rfl
        | some value =>
            have complete := ArrayGrammar.SourceAt.parse (ArrayGrammar.parseFuel_source bound other) fuel bound enough
            rw [found] at complete
            cases complete
    | some value =>
        exact (ArrayGrammar.SourceAt.parse (ArrayGrammar.parseFuel_source bound found)
          (text.length + 1) bound (by omega)).symm

theorem tableReadFuel_large {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) {arrays : ArrayBindings.Table}
    (metadata : ArrayBindings.ValidTable text arrays) {initials : ArrayBindings.Initials}
    (initialsValid : ArrayBindings.ValidInitials initials) (elaborating : Bool)
    (fuel position maskFirst maskAfter : Nat) (allowSign : Bool) (arrayReads : ArrayReadMode)
    (bound : position ≤ text.length + 1) (large : text.length < fuel) :
    tableReadFuel fuel text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads =
      ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads := by
  by_cases zero : position = 0
  · subst position
    rw [tableReadFuel_correspondence valid metadata initialsValid elaborating fuel 0 maskFirst maskAfter allowSign arrayReads (by omega)]
    simp [ArrayGrammar.read, ArrayGrammar.parseFuel_zero, ArrayGrammar.summarize]
  · exact tableReadFuel_eq_read valid metadata initialsValid elaborating fuel position maskFirst maskAfter allowSign arrayReads bound (by omega)

theorem table_read_zero_result {text : Source} {names : Environment} {arrays : ArrayBindings.Table}
    {position maskFirst maskAfter : Nat} {allowSign elaborating : Bool} {initials : ArrayBindings.Initials}
    {arrayReads : ArrayReadMode}
    (zero : (ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads).after = 0) :
    ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads = invalid :=
  summarizeTable_zero arrays initials elaborating zero

theorem table_read_bounds {text : Source} {names : Environment} {arrays : ArrayBindings.Table}
    {position maskFirst maskAfter : Nat} {allowSign elaborating : Bool} {initials : ArrayBindings.Initials}
    {arrayReads : ArrayReadMode} (bound : position ≤ text.length + 1)
    (success : (ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads).after ≠ 0) :
    position < (ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads).after ∧
      (ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads).after ≤ text.length + 1 ∧
      0 < (ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads).operands ∧
      (ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads).operands ≤ maxOperands := by
  obtain ⟨value, bounds, found, _, limit, _, result⟩ := ArrayGrammar.summarize_success success
  have cursor := ArrayGrammar.parseFuel_bounds bound found
  rw [ArrayGrammar.read, result]
  exact ⟨cursor.1, cursor.2, leaves_positive value.expression, limit⟩

theorem table_read_type {text : Source} (valid : ValidText text) {position maskFirst maskAfter : Nat}
    {names : Environment} {allowSign : Bool} {arrays : ArrayBindings.Table}
    {initials : ArrayBindings.Initials} {elaborating : Bool} {arrayReads : ArrayReadMode}
    (bound : position ≤ text.length + 1) :
    ResultType (ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads) := by
  by_cases zero : (ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads).after = 0
  · rw [table_read_zero_result zero]
    exact invalid_type
  · have limits := table_read_bounds bound zero
    obtain ⟨expression, inferred, operands, _⟩ := ArrayGrammar.read_has_expression zero
    exact ⟨by have length := valid.2; omega, Integer.Expr.infer_bounded inferred, limits.2.2.2⟩

end Silver.ScalarExpression.Native
