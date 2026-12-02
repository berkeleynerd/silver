module

public import Silver.ScalarCallConditionNativeComplete

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Compose Predicate PackageBindings ScalarReadEffects

variable {file : OriginalFile}

/-- The Boolean model declarations are interpreted against their own leaf
reader at the current source suffix. -/
structure BooleanEquationsFrom (s : Site file) (models : Workers.Models) (leaf : Leaf) (lower : Nat) : Prop where
  boolean : ∀ p f, lower ≤ p → s.inputs.outputDomain p f f.count → models.read .booleanRelation s.inputs.frame p f =
    booleanRelationBody.eval (models.read .booleanFactor) s.inputs.frame p f
  factor : ∀ p f, lower ≤ p → s.inputs.outputDomain p f f.count → models.read .booleanFactor s.inputs.frame p f =
    factorBody.eval (models.read .primary) s.inputs.frame p f
  primary : ∀ p f, lower ≤ p → s.inputs.outputDomain p f f.count → models.read .primary s.inputs.frame p f =
    primaryBody.eval leaf (models.read .condition) s.inputs.frame p f

/-- Only the current source suffix is needed when interpreting a condition.
This keeps the Integer/Boolean recursion ordered: Integer at this cursor may
depend on Boolean actuals strictly later, while Condition may use Integer here. -/
structure EquationsFrom (s : Site file) (helpers : Native.ScalarHelpers.Calls) (models : Workers.Models)
    (out : Workers.Outputs) (lower : Nat) : Prop extends Workers.Definitions s.inputs models,
      BooleanEquationsFrom s models (booleanLeaf.eval (s.leaves out)) lower where
  relation : ∀ p f, lower ≤ p → s.inputs.outputDomain p f f.count → models.read .relation s.inputs.frame p f =
    relationBody.eval (s.calls helpers) (models.read .booleanRelation) s.inputs.frame p f

theorem Equations.from (s : Site file) {helpers models out} (equations : Equations s helpers models out)
    (lower : Nat) : EquationsFrom s helpers models out lower where
  toDefinitions := equations.toDefinitions
  relation := fun p f _ => equations.relation p f
  boolean := fun p f _ => equations.boolean p f
  factor := fun p f _ => equations.factor p f
  primary := fun p f _ => equations.primary p f

attribute [local irreducible] reachedSource selectedBodies

theorem boolean_from_leaf (s : Site file) {models out lower} (leaf : Leaf)
    (equations : BooleanEquationsFrom s models leaf lower) (verified : Workers.Refinement models out)
    {facts p} (past : lower ≤ p) (legal : s.inputs.outputDomain p facts facts.count)
    (leaves : ∀ q, p ≤ q → q ≤ file.prefixBytes.length + 1 →
      leaf s.inputs.frame q facts = leafProjection s.inputs.effects (s.flags.read facts q))
    (child : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 → out.read .condition s.inputs q facts facts.count =
      project s.inputs.effects facts ((s.readers.condition s.policy.mode).read facts q)) :
    models.read .booleanRelation s.inputs.frame p facts = project s.inputs.effects facts ((s.option .boolean).read facts p) := by
  have domain {q : Nat} (b : q ≤ file.prefixBytes.length + 1) : s.inputs.outputDomain q facts facts.count := ⟨legal.1, b, legal.2.2.1, rfl⟩
  have primary (q : Nat) (forward : p ≤ q) (b : q ≤ file.prefixBytes.length + 1) :
      models.read .primary s.inputs.frame q facts = project s.inputs.effects facts (s.primary.read facts q) := by
    apply (equations.primary q facts (Nat.le_trans past forward) (domain b)).trans
    exact primary_projection s.inputs.effects s.flags (s.readers.condition s.policy.mode) leaf
      (models.read .condition) facts (reached_flags_zero facts) (leaves q forward b) (fun _ _ => reached_flags_unrefined)
      (fun i later lim => (verified.read .condition s.inputs i facts facts.count (domain lim)).2.2.2.1.symm.trans
        (child i (Nat.lt_of_le_of_lt forward later) lim)) b
  apply (equations.boolean p facts past legal).trans
  change booleanRelationBody.eval (models.read .booleanFactor) s.inputs.frame p facts = project s.inputs.effects facts
    ((conditionComparisons (conditionFactors s.primary)).read facts p)
  refine boolean_relation_projection (frame := s.inputs.frame) s.inputs.effects (conditionFactors s.primary)
    (models.read .booleanFactor) facts (p := p) ?_ legal.2.1
  intro q forward bound
  exact (equations.factor q facts (Nat.le_trans past forward) (domain bound)).trans
    (factor_projection s.inputs.effects s.primary (models.read .primary) facts (fun i qi => primary i (Nat.le_trans forward qi)) bound)

/-- One complete condition step, with recursive Boolean reads supplied only
at strictly later positions and every flow produced by its logical chain.
Together with the physical Integer step this permits one source-distance
induction over the mutually recursive actual readers. -/
theorem worker_condition_step (s : Site file) (tables : Tables s) (helpers : Native.ScalarHelpers.Calls)
    (primitive : Native.ScalarHelpers.PrimitiveMeaning helpers) (definitions : Native.ScalarHelpers.DefinitionEquations helpers)
    (models : Workers.Models) (out : Workers.Outputs) (p : Nat)
    (equations : EquationsFrom s helpers models out p)
    (verified : Workers.Refinement models out)
    (child : ∀ q f, p < q → s.inputs.outputDomain q f f.count →
      out.read .condition s.inputs q f f.count = project s.inputs.effects f ((s.readers.condition s.policy.mode).read f q))
    (facts : ActiveFlow) (count : Nat) (start : file.first ≤ p) (legal : s.inputs.outputDomain p facts count) :
    out.read .condition s.inputs p facts count = project s.inputs.effects facts ((s.readers.condition s.policy.mode).read facts p) := by
  have atOrAfter : Workers.RelationFrom s.inputs models s.relations p := by
    intro q flow forward domain
    apply (equations.relation q flow forward domain).trans
    apply relation_projection s helpers primitive definitions tables.ready (models.read .booleanRelation) flow
      (Nat.le_trans start forward) domain (tables.zero flow domain.2.2.1)
    apply boolean_from_leaf s (booleanLeaf.eval (s.leaves out)) equations.toBooleanEquationsFrom verified forward domain
    · intro r after bound
      apply leaf_at s tables out (Nat.le_trans (Nat.le_trans start forward) after) ⟨domain.1, bound, domain.2.2.1, rfl⟩
      intro i later b
      exact child i flow (Nat.lt_of_le_of_lt (Nat.le_trans forward after) later) ⟨domain.1, b, domain.2.2.1, rfl⟩
    · intro i later b
      exact child i flow (Nat.lt_of_le_of_lt forward later) ⟨domain.1, b, domain.2.2.1, rfl⟩
  exact (Workers.worker_condition_from verified equations.toDefinitions atOrAfter legal).trans
    (congrArg (project s.inputs.effects facts) (s.unfold_condition facts legal.2.1).symm)

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
