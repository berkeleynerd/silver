module

public import Silver.ScalarExpressionNativeTableRecursion
public import Silver.ScalarExpressionNativeArrayRecursion

@[expose] public section

namespace Silver.ScalarExpression.Native

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem tableReadStep_congr {text : Source} {names : Environment}
    (left right : TableReader) (position maskFirst maskAfter : Nat) (allowSign : Bool)
    (arrays : ArrayBindings.Table) (initials : ArrayBindings.Initials) (elaborating : Bool)
    (arrayReads : ArrayReadMode) (bound : position ≤ text.length + 1)
    (same : ∀ next sign, next ≤ text.length + 1 →
      left text next names maskFirst maskAfter sign arrays initials elaborating arrayReads =
        right text next names maskFirst maskAfter sign arrays initials elaborating arrayReads)
    (indexSame : ∀ next, next ≤ text.length + 1 →
      left text next names maskFirst maskAfter true arrays [] false .noElements =
        right text next names maskFirst maskAfter true arrays [] false .noElements) :
    tableReadStep (@left) text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads =
      tableReadStep (@right) text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads := by
  apply checkedNestedStep_congr _ (fun next within => same next true within) bound allowSign
  intro q _
  dsimp only
  split
  · rfl
  · simp only [tableAtomStep_dispatch]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · simp only [tableArrayAtomStep]
            split
            · rfl
            · rename_i opening
              rw [indexSame _ (symbol_bounds (nameAfter_cursor_bound text _) (not_or.mp opening).1).2]

theorem table_read_step {text : Source} {names : Environment}
    (valid : ValidEnvironment text names) {arrays : ArrayBindings.Table}
    (metadata : ArrayBindings.ValidTable text arrays) {initials : ArrayBindings.Initials}
    (initialsValid : ArrayBindings.ValidInitials initials) (elaborating : Bool)
    (position maskFirst maskAfter : Nat) (allowSign : Bool) (arrayReads : ArrayReadMode)
    (bound : position ≤ text.length + 1) :
    tableReadStep (@tableReader) text position names maskFirst maskAfter allowSign arrays initials elaborating arrayReads =
      ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating arrayReads := by
  have equation := tableReadFuel_large valid metadata initialsValid elaborating
    (text.length + 2) position maskFirst maskAfter allowSign arrayReads bound (by omega)
  rw [show text.length + 2 = (text.length + 1) + 1 from rfl, tableReadFuel] at equation
  have same := tableReadStep_congr (text := text) (names := names) (@tableReadFuel (text.length + 1))
    (@tableReader) position maskFirst maskAfter allowSign arrays initials elaborating arrayReads bound
    (by
      intro next sign nextBound
      exact tableReadFuel_large valid metadata initialsValid elaborating
        _ next maskFirst maskAfter sign arrayReads nextBound (by omega))
    (by
      intro next nextBound
      exact tableReadFuel_large valid metadata (by simp [ArrayBindings.ValidInitials]) false
        _ next maskFirst maskAfter true .noElements nextBound (by omega))
  exact same.symm.trans equation

private theorem tableAtom_empty (text : Source) (names : Environment) (maskFirst maskAfter : Nat)
    (child : ArrayReadMode → Nat → Option Parsed) (mode : ArrayReadMode) (p : Nat) :
    ArrayGrammar.tableAtom text names {} maskFirst maskAfter child mode p = atom text p names maskFirst maskAfter false := by
  have skipped : atom text (skip text p) names maskFirst maskAfter false = atom text p names maskFirst maskAfter false := by
    simp only [atom, table_skip_idempotent]
  unfold ArrayGrammar.tableAtom
  dsimp only
  split
  · rename_i bad
    simp [atom, bad]
  · rw [skipped]
    cases ordinary : atom text p names maskFirst maskAfter false with
    | some value => rfl
    | none =>
        simp [ArrayGrammar.attributeAtom, ArrayAttributes.parse, ArrayAttributes.selectedShape,
          ArrayBindings.lookup, ArrayBindings.lookupFrom, ArrayBindings.lookupType, ArrayBindings.lookupTypeFrom]

theorem table_parse_empty (fuel : Nat) (text : Source) (position : Nat) (names : Environment)
    (maskFirst maskAfter : Nat) (allowSign : Bool) (arrayReads : ArrayReadMode) :
    ArrayGrammar.parseFuel fuel text position names {} maskFirst maskAfter allowSign arrayReads =
      parseFuel fuel text position names maskFirst maskAfter allowSign := by
  induction fuel generalizing position allowSign arrayReads with
  | zero => rfl
  | succ fuel ih =>
      let tableChild := fun mode q => ArrayGrammar.parseFuel fuel text q names {} maskFirst maskAfter true mode
      let scalarChild := fun q => parseFuel fuel text q names maskFirst maskAfter true
      change Precedence.readExpression text
          (Precedence.readPrimary text (ArrayGrammar.tableAtom text names {} maskFirst maskAfter tableChild arrayReads)
            (tableChild arrayReads)) position allowSign =
        Precedence.readExpression text
          (Precedence.readPrimary text (fun q => atom text q names maskFirst maskAfter false) scalarChild) position allowSign
      have heads := funext (tableAtom_empty text names maskFirst maskAfter tableChild arrayReads)
      have groups : tableChild arrayReads = scalarChild := funext (fun q => ih q true arrayReads)
      rw [heads, groups]

theorem table_read_empty (text : Source) (position : Nat) (names : Environment)
    (maskFirst maskAfter : Nat) (allowSign : Bool) (initials : ArrayBindings.Initials)
    (elaborating : Bool) (arrayReads : ArrayReadMode) :
    ArrayGrammar.read text position names {} maskFirst maskAfter allowSign initials elaborating arrayReads =
      read text position names maskFirst maskAfter allowSign := by
  unfold ArrayGrammar.read read
  rw [table_parse_empty]
  cases parseFuel (text.length + 1) text position names maskFirst maskAfter allowSign <;>
    rfl

end Silver.ScalarExpression.Native
