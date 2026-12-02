module

public import Silver.ScalarCallConditionNativeSlots

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarReadEffects SourceBridge

/-- Explicit positions in the nested calls.  Each uses the incoming flow and
forwards the physical initializer array, catalogue and policy without change. -/
inductive ModelPosition | entry | afterToken | afterComparison

def ModelPosition.render : ModelPosition → List String
  | .entry => ["position"] | .afterToken => ["after"] | .afterComparison => ["operator", ".", "after"]

def ModelPosition.eval (position token comparison : Nat) : ModelPosition → Nat
  | .entry => position | .afterToken => token | .afterComparison => comparison

def modelRead (name : String) (p : ModelPosition) (namedInitials := false) : List String :=
  [name] ++ expectedTokens "(Text, Context," ++ p.render ++ expectedTokens ", Facts," ++
    (if namedInitials then ["initials", "=>"] else []) ++ expectedTokens "Initials, Catalog => Catalog, Policy => Policy)"

inductive BranchField | yes | no

def BranchField.render : BranchField → List String
  | .yes => expectedTokens "Result.When_True" | .no => expectedTokens "Result.When_False"

def BranchField.eval (result : Result) : BranchField → ActiveFlow
  | .yes => result.value.whenTrue | .no => result.value.whenFalse

structure FactorBody where
  plain : ModelPosition
  negated : ModelPosition
  whenTrue : BranchField
  whenFalse : BranchField

def factorBody : FactorBody := ⟨.entry, .afterToken, .no, .yes⟩

def FactorBody.render (b : FactorBody) : List String :=
  expectedTokens "declare After : constant Literal_Position := Take_Token (Text, Position, Not_Keyword); begin (if After = 0 then" ++
    modelRead "primary_model" b.plain ++ expectedTokens "else (declare Result : constant Condition_Result (Facts.Count) :=" ++
    modelRead "primary_model" b.negated ++ expectedTokens "; begin (Result.Count, Result.After," ++ b.whenTrue.render ++ [","] ++
    b.whenFalse.render ++ expectedTokens ", Result.Reads)))"

def FactorBody.eval (b : FactorBody) (primary : Relation) : Relation := fun frame p facts =>
  let after := Compose.fixedAfter frame.text p "not" true
  if after = 0 then primary frame (b.plain.eval p after 0) facts else
    let result := primary frame (b.negated.eval p after 0) facts
    ⟨result.count, ⟨result.value.after, b.whenTrue.eval result, b.whenFalse.eval result⟩, result.reads⟩

structure BooleanRelationBody where
  left : ModelPosition
  right : ModelPosition
  reads : UnionBody

def booleanRelationBody : BooleanRelationBody := ⟨.entry, .afterComparison, modelUnionBody⟩

def BooleanRelationBody.render (b : BooleanRelationBody) : List String :=
  expectedTokens "declare Left : constant Condition_Result (Facts.Count) :=" ++ modelRead "boolean_factor_model" b.left ++
    expectedTokens "; Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left.After); begin (if Left.After = 0 then Invalid_Condition (Facts) elsif Operator.After = 0 then Left elsif Operator.Operator not in Paths.Equal | Paths.Unequal then Invalid_Condition (Facts) else (declare Right : constant Condition_Result (Facts.Count) :=" ++
    modelRead "boolean_factor_model" b.right ++ expectedTokens "; begin (if Right.After = 0 then Invalid_Condition (Facts) else (Facts.Count, Right.After, Facts, Facts, Scalar_Expressions.Union_Reads (" ++
    b.reads.first.render ++ expectedTokens ".Reads," ++ b.reads.second.render ++ expectedTokens ".Reads)))))"

def BooleanRelationBody.eval (b : BooleanRelationBody) (factor : Relation) : Relation := fun frame p facts =>
  let left := factor frame (b.left.eval p 0 0) facts
  let op := comparisonAt frame.text left.value.after
  if left.value.after = 0 then invalid facts else if op.after = 0 then left else
    if op.operator ≠ .eq ∧ op.operator ≠ .ne then invalid facts else
      let right := factor frame (b.right.eval p 0 op.after) facts
      if right.value.after = 0 then invalid facts else
        ⟨facts.count, ⟨right.value.after, facts, facts⟩, b.reads.eval left.reads right.reads⟩

theorem factor_projection {frame : Frame} (origin : ReadEffects.Context) (g : ConditionGrammar frame.text) (primary : Relation)
    (facts : ActiveFlow) {p : Nat} (source : ∀ q, p ≤ q → q ≤ frame.text.length + 1 → primary frame q facts = project origin facts (g.read facts q))
    (bound : p ≤ frame.text.length + 1) :
    factorBody.eval primary frame p facts = project origin facts ((conditionFactors g).read facts p) := by
  let after := Compose.fixedAfter frame.text p "not" true
  have extent : after ≤ frame.text.length + 1 := Compose.Expressions.model_fixed_valid frame.text p "not" true bound
  by_cases zero : after = 0
  · simpa only [FactorBody.eval, factorBody, ModelPosition.eval, conditionFactors, notToken, terminal, show Compose.fixedAfter frame.text p "not" true = after from rfl,
      zero, ↓reduceIte] using source p (Nat.le_refl _) bound
  · have later : p < after := Compose.Expressions.model_fixed_advances frame.text p "not" true bound (by decide) zero
    simp only [FactorBody.eval, factorBody, ModelPosition.eval, conditionFactors, notToken, terminal,
      show Compose.fixedAfter frame.text p "not" true = after from rfl, zero, ↓reduceIte, source after (Nat.le_of_lt later) extent]
    cases read : g.read facts after <;> rfl

private theorem compare_right (origin : ReadEffects.Context) (facts : ActiveFlow) (left : ConditionReading)
    (op : Comparison) (reading : Option ConditionReading) (raw : Result)
    (same : raw = project origin facts reading) (advances : ∀ r, reading = some r → r.original.after ≠ 0) :
    (if op ≠ .eq ∧ op ≠ .ne then invalid facts else
      if raw.value.after = 0 then invalid facts else
        ⟨facts.count, ⟨raw.value.after, facts, facts⟩, modelUnionBody.eval (effects origin left) raw.reads⟩) =
    project origin facts ((booleanDifference op).bind fun different => reading.map fun right => left.comparison right different facts) := by
  subst raw
  cases reading with
  | none => cases op <;> rfl
  | some r =>
    have live := advances r rfl
    cases op <;> simp only [booleanDifference, ne_eq, not_true_eq_false, false_and, and_false,
      reduceCtorEq, not_false_eq_true, and_self, ↓reduceIte, Option.bind_some, Option.bind_none, Option.map_some,
      project, accepted, ConditionReading.result, live, model_union_reads, effects_comparison] <;> rfl

theorem boolean_relation_projection {frame : Frame} (origin : ReadEffects.Context) (g : ConditionGrammar frame.text) (factor : Relation)
    (facts : ActiveFlow) {p : Nat} (source : ∀ q, p ≤ q → q ≤ frame.text.length + 1 → factor frame q facts = project origin facts (g.read facts q))
    (bound : p ≤ frame.text.length + 1) :
    booleanRelationBody.eval factor frame p facts = project origin facts ((conditionComparisons g).read facts p) := by
  unfold BooleanRelationBody.eval
  simp only [booleanRelationBody, ModelPosition.eval, source p (Nat.le_refl _) bound, conditionComparisons]
  cases first : g.read facts p with
  | none => rfl
  | some left =>
    have l := g.bounds bound ((g.recognizes bound).mp first)
    have leftNonzero : left.original.after ≠ 0 := by omega
    simp only [project, accepted, ConditionReading.result, leftNonzero, ↓reduceIte, Bind.bind, Option.bind, comparisons_eq]
    by_cases noOp : (comparisonAt frame.text left.original.after).after = 0
    · simp only [noOp, ↓reduceIte]
    · have token : (comparisons frame.text).read left.original.after = some
          ((comparisonAt frame.text left.original.after).after, (comparisonAt frame.text left.original.after).operator) := by
        rw [comparisons_eq]; simp only [noOp, ↓reduceIte]
      have next := (comparisons frame.text).bounds l.2 (((comparisons frame.text).recognizes l.2).mp token)
      simp only [noOp, ↓reduceIte]
      apply compare_right origin facts left _ _ _ (source _ (Nat.le_of_lt (Nat.lt_trans l.1 next.1)) next.2)
      intro right parsed
      have span := g.bounds next.2 ((g.recognizes next.2).mp parsed)
      omega

structure BooleanModelsChecked (tokens : List String) : Prop where
  factor : Source.expressionBody "boolean_factor_model" tokens = some factorBody.render
  booleanRelation : Source.expressionBody "boolean_relation_model" tokens = some booleanRelationBody.render

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
