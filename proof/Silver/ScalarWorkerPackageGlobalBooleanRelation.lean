module

public import Silver.ScalarWorkerPackageGlobalRelations
public import Silver.ScalarWorkerPackageGlobalTextExclusion

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open BooleanElaboration.Native (closedReader closedReader_bounds closed_stage_equation)
open ArrayBindings.InitializerCells

private theorem ConditionFrame.scalar_kind {file s first last cells} (h : ConditionFrame file s first last cells)
    {p : Nat} (bound : p ≤ file.prefixBytes.length + 1)
    (present : (ScalarExpression.read file.prefixBytes p s.scalarNames (elaborating := true)).after ≠ 0) :
    operandKind file (initializationContext s first last) PackageNoCalls.noFunctions ⟨0, 0⟩ p = .integer := by
  obtain ⟨_, read⟩ := ScalarExpression.read_sound bound present
  exact PackageNoCalls.Classifier.scalar_operand rfl _ h.classified.scalarRows read

/-- A static Boolean factor selects the physical Boolean reader and excludes
every operand the inherited relation tries before its Boolean reader. -/
private theorem ConditionFrame.boolean_dispatch {file s first last cells} (h : ConditionFrame file s first last cells)
    (lib : PhysicalLibrary) (p : Nat) (f : ActiveFlow) (positive : p ≠ 0) (bound : p ≤ file.prefixBytes.length + 1)
    (flow : Predicate.Native.ValidFlow (initializerContext s first last) f) (stored : InitialValues s f)
    (present : (closedReader .factor file.prefixBytes s p).after ≠ 0) :
    let a := conditionInputs file s first last cells
    (lib.models.read .relation a.frame p f).value = (lib.models.read .booleanRelation a.frame p f).value ∧
      readRelation file.prefixBytes a.context.model p f = readBooleanRelation file.prefixBytes a.context.model p f := by
  let t := file.prefixBytes
  let c := initializationContext s first last
  let a := conditionInputs file s first last cells
  have kind := PackageNoCalls.Classifier.boolean_operand h.classified (cat := PackageNoCalls.noFunctions) rfl
    ⟨0, 0⟩ bound present
  have dispatch : (lib.relationCalls file a).classify a.frame p = .boolean := h.classification lib bound .boolean kind
  have length : (lengthAt t c p false).after = 0 := by
    simp [lengthAt, h.classified.strings, lookupName, lookupFrom, lookupList, c, t]
  constructor
  · change (lib.models.read .relation a.frame p f).value = (lib.models.read .booleanRelation a.frame p f).value
    rw [lib.equations.relation file a p f rfl ⟨h.ready, bound, flow, rfl⟩]
    dsimp only [RelationBody.eval, relationBody, ModelPosition.eval]
    rw [ite_eq_right positive, ite_eq_left (show (lib.relationCalls file a).classify a.frame p = .boolean ∧
      (lengthAt a.frame.text a.frame.context p false).after = 0 from ⟨dispatch, length⟩)]
  · have scalar : (ScalarExpression.read t p s.scalarNames (elaborating := true)).after = 0 := by
      apply Classical.byContradiction
      intro hit
      have other := h.scalar_kind bound hit
      rw [kind] at other
      cases other
    have noScalar : (readScalarInFlow t c p f).after = 0 :=
      (congrArg ScalarExpression.Result.after (initial_scalar t s p first last h.arrays f stored)).trans scalar
    have noString : (readStringInFlow t c p f).after = 0 :=
      PackageNoCalls.Classifier.string_excluded h.classified bound present f
    have noCharacter : (characterCondition t c p f).after = 0 :=
      PackageNoCalls.Classifier.character_excluded h.classified.strings p f
    change readRelation t c p f = readBooleanRelation t c p f
    rw [readRelation, ite_eq_right positive]
    dsimp only
    split
    · rfl
    · simp only [length, noScalar, noString, noCharacter, ne_eq, not_true_eq_false, ↓reduceIte, ite_self]

/-- On each successful original static relation, the physical and inherited
condition readers reject together or return the original cursor and identical
outcome flows. Comparisons read both factors with the incoming flow. -/
theorem ConditionFrame.relation_stage {file s first last cells} (h : ConditionFrame file s first last cells)
    (lib : PhysicalLibrary) (p : Nat) (f : ActiveFlow) (pos : 0 < p) (bound : p ≤ file.prefixBytes.length + 1)
    (flow : Predicate.Native.ValidFlow (initializerContext s first last) f) (stored : InitialValues s f)
    (present : (closedReader .relation file.prefixBytes s p).after ≠ 0)
    (factor : ∀ q, p ≤ q → q ≤ file.prefixBytes.length + 1 → (closedReader .factor file.prefixBytes s q).after ≠ 0 →
      StageAgreement s (closedReader .factor file.prefixBytes s q).after
        (lib.models.read .booleanFactor (conditionInputs file s first last cells).frame q f).value
        (readBooleanFactor file.prefixBytes (initializationContext s first last) q f)) :
    StageAgreement s (closedReader .relation file.prefixBytes s p).after
      (lib.models.read .relation (conditionInputs file s first last cells).frame p f).value
      (readRelation file.prefixBytes (initializationContext s first last) p f) := by
  let t := file.prefixBytes
  let c := initializationContext s first last
  let a := conditionInputs file s first last cells
  let scalar := fun q => ScalarExpression.read t q s.scalarNames (elaborating := true)
  let scalarOp := comparisonAt t (scalar p).after
  let flag := fun q => closedReader .factor t s q
  let flagOp := comparisonAt t (flag p).after
  have entry := Nat.ne_of_gt pos
  have stat := closed_stage_equation t s .relation p bound
  change closedReader .relation t s p =
    (if (scalar p).after ≠ 0 ∧ scalarOp.after ≠ 0 then
      if (scalar scalarOp.after).after = 0 ∨ (scalar p).bounds.isEmpty = true ∨ (scalar scalarOp.after).bounds.isEmpty = true ∨
          (scalar p).bounds.lower ≠ (scalar p).bounds.upper ∨ (scalar scalarOp.after).bounds.lower ≠ (scalar scalarOp.after).bounds.upper
        then BooleanElaboration.Native.invalid else ⟨(scalar scalarOp.after).after, _⟩
    else if (flag p).after = 0 then BooleanElaboration.Native.invalid else
      if flagOp.after = 0 then flag p else if flagOp.operator ≠ .eq ∧ flagOp.operator ≠ .ne then BooleanElaboration.Native.invalid
      else if (flag flagOp.after).after = 0 then BooleanElaboration.Native.invalid else ⟨(flag flagOp.after).after, _⟩) at stat
  change StageAgreement s (closedReader .relation t s p).after (lib.models.read .relation a.frame p f).value (readRelation t c p f)
  have impossible (zero : closedReader .relation t s p = BooleanElaboration.Native.invalid) : False :=
    present (congrArg BooleanElaboration.Native.Result.after zero)
  by_cases scalarArm : (scalar p).after ≠ 0 ∧ scalarOp.after ≠ 0
  · rw [ite_eq_left scalarArm] at stat
    split at stat
    · exact False.elim (impossible stat)
    · rename_i valid
      have right : (scalar scalarOp.after).after ≠ 0 := fun zero => valid (Or.inl zero)
      have plain : fixedAfter t p "not" true = 0 := by
        apply Classical.byContradiction
        intro negated
        have kind := h.scalar_kind bound scalarArm.1
        have opposite := PackageNoCalls.Classifier.not_operand c PackageNoCalls.noFunctions ⟨0, 0⟩ bound negated
        cases kind.symm.trans opposite
      rw [stat]
      exact h.integer_relation lib p f entry bound flow stored plain scalarArm.1 scalarArm.2 right
  · rw [ite_eq_right scalarArm] at stat
    by_cases missing : (flag p).after = 0
    · rw [ite_eq_left missing] at stat
      exact False.elim (impossible stat)
    · rw [ite_eq_right missing] at stat
      obtain ⟨physical, inherited⟩ := h.boolean_dispatch lib p f entry bound flow stored missing
      change (lib.models.read .relation a.frame p f).value = (lib.models.read .booleanRelation a.frame p f).value at physical
      change readRelation t c p f = readBooleanRelation t c p f at inherited
      rw [physical, inherited, lib.equations.boolean a p f ⟨h.ready, bound, flow, rfl⟩, readBooleanRelation]
      dsimp only [BooleanRelationBody.eval, booleanRelationBody, ModelPosition.eval]
      have left : StageAgreement s (flag p).after (lib.models.read .booleanFactor a.frame p f).value (readBooleanFactor t c p f) :=
        factor p (Nat.le_refl _) bound missing
      cases left with
      | rejected l r =>
        simp only [l, r, ↓reduceIte]
        exact .rejected rfl rfl
      | accepted same cursor yes no =>
        change (lib.models.read .booleanFactor a.frame p f).value.after = (flag p).after at cursor
        have other := (congrArg ConditionResult.after same.symm).trans cursor
        simp only [show a.frame.text = t from rfl, cursor, other, missing,
          show comparisonAt t (flag p).after = flagOp from rfl, ↓reduceIte]
        by_cases noOp : flagOp.after = 0
        · rw [ite_eq_left noOp] at stat
          simp only [noOp, ↓reduceIte]
          exact .accepted same (cursor.trans (congrArg BooleanElaboration.Native.Result.after stat).symm) yes no
        · rw [ite_eq_right noOp] at stat
          by_cases wrong : flagOp.operator ≠ .eq ∧ flagOp.operator ≠ .ne
          · rw [ite_eq_left wrong] at stat
            exact False.elim (impossible stat)
          · rw [ite_eq_right wrong] at stat
            by_cases absent : (flag flagOp.after).after = 0
            · rw [ite_eq_left absent] at stat
              exact False.elim (impossible stat)
            · rw [ite_eq_right absent] at stat
              have span := closedReader_bounds t s .factor p bound missing
              have extent : flagOp.after ≤ t.length + 1 := comparison_bound _ _ span.2
              have advances : p < flagOp.after := Nat.lt_trans span.1 (Predicate.Native.comparison_progress _ _ span.2 noOp)
              have decreases := Predicate.Native.remaining_lt extent advances
              simp only [noOp, wrong, decreases, ↓reduceIte]
              have right : StageAgreement s (flag flagOp.after).after (lib.models.read .booleanFactor a.frame flagOp.after f).value
                  (readBooleanFactor t c flagOp.after f) := factor flagOp.after (Nat.le_of_lt advances) extent absent
              cases right with
              | rejected l r =>
                simp only [l, r, ↓reduceIte]
                exact .rejected rfl rfl
              | accepted eq rightCursor _ _ =>
                change (lib.models.read .booleanFactor a.frame flagOp.after f).value.after = (flag flagOp.after).after at rightCursor
                have rightOther := (congrArg ConditionResult.after eq.symm).trans rightCursor
                simp only [rightCursor, rightOther, absent, ↓reduceIte]
                exact .accepted rfl (congrArg BooleanElaboration.Native.Result.after stat).symm stored stored

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
