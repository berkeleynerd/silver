module

public import Silver.ComposeArrayNativeBounds
public import Silver.ScalarInitializerSourceArrayRows

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

attribute [local irreducible] ScalarExpression.ArrayGrammar.read Compose.scalarTypeAt Compose.arrayTypeAt

/-- An admitted static bound or singleton choice reads only scalar slots.
Its inferred interval therefore agrees across all raw array-cell stores. -/
theorem staticArrayIndex_ranges {text names arrays maskFirst maskAfter mode allowSign p parsed}
    (source : ScalarExpression.ArrayGrammar.SourceAt text names arrays maskFirst maskAfter mode allowSign p parsed)
    (fixed : ScalarExpression.isStatic names parsed.expression = true) (count : names.length ≤ ArrayBindings.scalarLimit)
    (left right : ArrayBindings.InitializerCells.Storage) (elaborating : Bool) :
    parsed.expression.infer (ArrayBindings.InitializerCells.projectRanges arrays.items left elaborating (ScalarExpression.ranges names)) =
      parsed.expression.infer (ArrayBindings.InitializerCells.projectRanges arrays.items right elaborating (ScalarExpression.ranges names)) := by
  have noRead {expr : Integer.Expr} (static : ScalarExpression.isStatic names expr = true) : expr.hasArray = false := by
    induction expr <;> simp_all [ScalarExpression.isStatic, Integer.Expr.hasArray]
  apply Integer.Expr.infer_readsOnly (source.noArray_readsOnly (noRead fixed))
  intro index member
  rw [ArrayBindings.InitializerCells.projectRanges_scalar _ _ _ _ (Nat.le_trans member.2 count),
    ArrayBindings.InitializerCells.projectRanges_scalar _ _ _ _ (Nat.le_trans member.2 count)]

theorem staticArrayIndex_inferred {text names arrays maskFirst maskAfter mode allowSign p expression result initials elaborating}
    (source : ScalarExpression.ArrayGrammar.At text names p expression result maskFirst maskAfter allowSign arrays initials elaborating mode)
    (fixed : result.isStatic = true) (count : names.length ≤ ArrayBindings.scalarLimit) (cells : ArrayBindings.InitializerCells.Storage) :
    expression.infer (ArrayBindings.InitializerCells.projectRanges arrays.items cells elaborating (ScalarExpression.ranges names)) =
      some result.bounds := by
  have same := staticArrayIndex_ranges source.source (source.staticValue.symm.trans fixed) count
    cells (ArrayBindings.InitializerCells.ofList (initials.map Interval.singleton)) elaborating
  rw [ArrayBindings.InitializerCells.projectRanges_singletons] at same
  exact same.trans source.inferred

/-- An anonymous array header contains both written static index expressions.
The component type can be Integer or Boolean. -/
theorem arrayIndexSources {text state} (parts : Compose.ArrayDeclarationParts)
    (source : Compose.arrayDeclarationParts text state = parts) (anonymous : parts.typeId = 0)
    (low : parts.lower.after ≠ 0) (high : parts.upper.after ≠ 0) :
    ∃ lower upper, ScalarExpression.ArrayGrammar.At text state.scalarNames (Compose.fixedAfter text parts.arrayAfter "(" false)
        lower parts.lower (arrays := state.arrayNames.table) (initials := state.arrayNames.values) (elaborating := true) ∧
      ScalarExpression.ArrayGrammar.At text state.scalarNames (Compose.fixedAfter text parts.lower.after ".." false)
        upper parts.upper (arrays := state.arrayNames.table) (initials := state.arrayNames.values) (elaborating := true) := by
  have lower : parts.lower = ScalarExpression.ArrayGrammar.read text (Compose.fixedAfter text parts.arrayAfter "(" false)
      state.scalarNames state.arrayNames.table (initials := state.arrayNames.values) (elaborating := true) := by
    subst parts
    unfold Compose.arrayDeclarationParts at anonymous ⊢
    dsimp only at anonymous ⊢
    simp only [anonymous, ne_eq, not_true_eq_false, ↓reduceIte]
  have upper : parts.upper = ScalarExpression.ArrayGrammar.read text (Compose.fixedAfter text parts.lower.after ".." false)
      state.scalarNames state.arrayNames.table (initials := state.arrayNames.values) (elaborating := true) := by
    subst parts
    unfold Compose.arrayDeclarationParts at anonymous ⊢
    dsimp only at anonymous ⊢
    simp only [anonymous, ne_eq, not_true_eq_false, ↓reduceIte]
  obtain ⟨lo, loSource⟩ := ScalarExpression.ArrayGrammar.read_sound (Compose.fixedAfter_result_bound text _ "(" false (by decide))
    (lower ▸ low)
  obtain ⟨hi, hiSource⟩ := ScalarExpression.ArrayGrammar.read_sound (Compose.fixedAfter_result_bound text _ ".." false (by decide))
    (upper ▸ high)
  exact ⟨lo, hi, lower.symm ▸ loSource, upper.symm ▸ hiSource⟩

private theorem skipped_token {text : Source} {pos : Nat} {token : String} {word : Bool}
    (spelling : 0 < token.toList.length) (present : Compose.fixedAfter text pos token word ≠ 0) :
    Compose.skipAt text pos < Compose.fixedAfter text pos token word := by
  have positive := Compose.fixedAfter_nonzero present
  simp only [Compose.fixedAfter, Compose.skipAt, positive, ↓reduceIte] at present ⊢
  split at present
  · rename_i accepted
    rw [ite_eq_left accepted]
    omega
  · contradiction

private theorem arrayHeaderStart {text state arguments} {parts : Compose.ArrayDeclarationParts}
    (source : Compose.arrayDeclarationParts text state = parts)
    (within : state.position ≤ text.length + 1) (name : Compose.newNameAllowed text state parts.first parts.after arguments = true)
    (lower : parts.lower.after ≠ 0) (upper : parts.upper.after ≠ 0) (position : parts.position ≠ 0)
    (types : ArrayBindings.ValidTypes text state.arrayNames.types) (subtypes : IntegerSubtypes.ValidEnvironment text state.subtypeNames) :
    state.position < parts.position ∧ parts.position ≤ text.length + 1 := by
  let base := if Compose.declarationConstantAfter text state ≠ 0 then Compose.declarationConstantAfter text state
    else Compose.declarationColonAfter text state
  have extent := Compose.Expressions.model_arrayParts_typeName text state within subtypes types (source ▸ position)
  rw [source] at extent
  have named : Compose.declarationFirst text state < Compose.declarationAfter text state := by
    subst parts
    exact (Compose.newNameAllowed_span _ _ _ _ _ name).2
  have typeStarts : state.position < parts.typeFirst := by
    by_cases anonymous : parts.typeId = 0
    · obtain ⟨_, _, lo, hi⟩ := arrayIndexSources parts source anonymous lower upper
      have low := lo.cursorBounds
      have high := hi.cursorBounds
      have array : parts.arrayAfter = Compose.fixedAfter text base "array" true := by subst parts; rfl
      have arrayPositive := Compose.fixedAfter_nonzero (Nat.ne_of_gt low.1)
      have atArray : Compose.fixedAfter text base "array" true ≠ 0 := array ▸ arrayPositive
      have baseBound : base ≤ text.length + 1 := by
        dsimp only [base]
        split
        · exact Compose.fixedAfter_result_bound text _ "constant" true (by decide)
        · exact Compose.fixedAfter_result_bound text _ ":" false (by decide)
      have basePositive := Compose.fixedAfter_nonzero atArray
      have skipped : base ≤ Compose.skipAt text base := (ScalarExpression.skip_bounds text base baseBound).1
      have start := declarationType_extent within named (show Compose.skipAt text base ≠ 0 by omega)
      have keyword : Compose.skipAt text base < parts.arrayAfter := array ▸ skipped_token (by decide) atArray
      have opening := Compose.Expressions.model_fixed_advances text _ "(" false
        (array ▸ Compose.fixedAfter_result_bound text _ "array" true (by decide)) (by decide) (Nat.ne_of_gt low.1)
      have separator := Compose.Expressions.model_fixed_advances text _ ".." false low.2.2 (by decide) (Nat.ne_of_gt high.1)
      let closed := Compose.fixedAfter text parts.upper.after ")" false
      let ofAfter := Compose.fixedAfter text closed "of" true
      have typeFirst : parts.typeFirst = Compose.skipAt text ofAfter := by
        subst parts
        dsimp only [ofAfter, closed]
        unfold Compose.arrayDeclarationParts at anonymous ⊢
        dsimp only at anonymous ⊢
        simp only [anonymous, ne_eq, not_true_eq_false, ↓reduceIte]
      have ofPositive : ofAfter ≠ 0 := by
        intro zero
        have h := extent.1
        rw [typeFirst, zero] at h
        exact Nat.lt_irrefl 0 h
      have closePositive := Compose.fixedAfter_nonzero ofPositive
      have right := Compose.Expressions.model_fixed_advances text _ ")" false high.2.2 (by decide) closePositive
      have marked := Compose.Expressions.model_fixed_advances text _ "of" true
        (Compose.fixedAfter_result_bound text _ ")" false (by decide)) (by decide) ofPositive
      have afterOf : ofAfter ≤ parts.typeFirst := typeFirst ▸
        (ScalarExpression.skip_bounds text ofAfter (Compose.fixedAfter_result_bound text _ "of" true (by decide))).1
      exact Nat.lt_of_lt_of_le (Nat.lt_trans start.1 (Nat.lt_trans keyword (Nat.lt_trans opening
        (Nat.lt_trans low.2.1 (Nat.lt_trans separator (Nat.lt_trans high.2.1 (Nat.lt_trans right marked))))))) afterOf
    · have typeFirst : parts.typeFirst = Compose.scalarDeclarationTypeFirst text state := by
        subst parts
        unfold Compose.arrayDeclarationParts at anonymous ⊢
        dsimp only at anonymous ⊢
        exact ite_eq_left anonymous
      rw [typeFirst] at extent ⊢
      exact (declarationType_extent within named (Nat.ne_of_gt extent.1)).1
  have shape : parts.position = Compose.fixedAfter text (Compose.fixedAfter text parts.typeAfter ":=" false) "(" false := by
    subst parts; rfl
  have opening : Compose.fixedAfter text (Compose.fixedAfter text parts.typeAfter ":=" false) "(" false ≠ 0 := shape ▸ position
  have assignment := Compose.Expressions.model_fixed_advances text _ ":=" false extent.2.2 (by decide) (Compose.fixedAfter_nonzero opening)
  have bracket := Compose.Expressions.model_fixed_advances text _ "(" false (Compose.fixedAfter_result_bound text _ ":=" false (by decide))
    (by decide) opening
  exact ⟨shape ▸ Nat.lt_trans typeStarts (Nat.lt_trans extent.2.1 (Nat.lt_trans assignment bracket)),
    shape ▸ Compose.fixedAfter_result_bound text _ "(" false (by decide)⟩

/-- The singleton association checks a written Ada-static choice before the
arrow. A positional aggregate begins at the header's opening parenthesis. -/
theorem arrayValuesStart_extent {text state arguments parts p}
    (source : Compose.arrayDeclarationParts text state = parts)
    (within : state.position ≤ text.length + 1) (name : Compose.newNameAllowed text state parts.first parts.after arguments = true)
    (lower : parts.lower.after ≠ 0) (upper : parts.upper.after ≠ 0) (position : parts.position ≠ 0)
    (types : ArrayBindings.ValidTypes text state.arrayNames.types) (subtypes : IntegerSubtypes.ValidEnvironment text state.subtypeNames)
    (aggregate : Compose.ArrayAggregateAt text state parts p) :
    state.position < p ∧ p ≤ text.length + 1 := by
  obtain ⟨start, bound⟩ := arrayHeaderStart source within name lower upper position types subtypes
  cases aggregate with
  | positional => exact ⟨start, bound⟩
  | singleton _ choice _ _ _ _ following =>
    have original := choice.cursorBounds
    exact ⟨Nat.lt_trans start (Nat.lt_trans original.2.1
      (Compose.Expressions.model_fixed_advances _ _ "=>" false original.2.2 (by decide) following)),
      Compose.fixedAfter_result_bound _ _ "=>" false (by decide)⟩

end Silver.ScalarFunctions.Initializers
