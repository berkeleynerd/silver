module

public import Silver.ScalarCallConditionNativeComplete

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Compose Predicate PackageBindings ScalarReadEffects

variable {file : OriginalFile}

/-- Only the current source suffix is needed when interpreting a condition.
This keeps the Integer/Boolean recursion ordered: Integer at this cursor may
depend on Boolean actuals strictly later, while Condition may use Integer here. -/
structure EquationsFrom (s : Site file) (helpers : Native.ScalarHelpers.Calls) (models : Workers.Models)
    (out : Workers.Outputs) (lower : Nat) : Prop extends Workers.Definitions s.inputs models where
  relation : ∀ p f, lower ≤ p → s.inputs.outputDomain p f f.count → models.read .relation s.inputs.frame p f =
    relationBody.eval (s.calls helpers) (models.read .booleanRelation) s.inputs.frame p f
  boolean : ∀ p f, lower ≤ p → s.inputs.outputDomain p f f.count → models.read .booleanRelation s.inputs.frame p f =
    booleanRelationBody.eval (models.read .booleanFactor) s.inputs.frame p f
  factor : ∀ p f, lower ≤ p → s.inputs.outputDomain p f f.count → models.read .booleanFactor s.inputs.frame p f =
    factorBody.eval (models.read .primary) s.inputs.frame p f
  primary : ∀ p f, lower ≤ p → s.inputs.outputDomain p f f.count → models.read .primary s.inputs.frame p f =
    primaryBody.eval (booleanLeaf.eval (s.leaves out)) (models.read .condition) s.inputs.frame p f

theorem Equations.from (s : Site file) {helpers models out} (equations : Equations s helpers models out)
    (lower : Nat) : EquationsFrom s helpers models out lower where
  toDefinitions := equations.toDefinitions
  relation := fun p f _ => equations.relation p f
  boolean := fun p f _ => equations.boolean p f
  factor := fun p f _ => equations.factor p f
  primary := fun p f _ => equations.primary p f

attribute [local irreducible] reachedSource selectedBodies

private theorem boolean_from (s : Site file) (tables : Tables s) {helpers models out lower}
    (equations : EquationsFrom s helpers models out lower) (verified : Workers.Refinement models out)
    {facts p} (start : file.first ≤ p) (past : lower ≤ p) (legal : s.inputs.outputDomain p facts facts.count)
    (child : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 → out.read .condition s.inputs q facts facts.count =
      project s.inputs.effects facts ((s.readers.condition s.policy.mode).read facts q)) :
    models.read .booleanRelation s.inputs.frame p facts = project s.inputs.effects facts ((s.option .boolean).read facts p) := by
  have domain {q : Nat} (b : q ≤ file.prefixBytes.length + 1) : s.inputs.outputDomain q facts facts.count := ⟨legal.1, b, legal.2.2.1, rfl⟩
  have primary (q : Nat) (forward : p ≤ q) (b : q ≤ file.prefixBytes.length + 1) :
      models.read .primary s.inputs.frame q facts = project s.inputs.effects facts (s.primary.read facts q) := by
    have leaf := leaf_at s tables out (Nat.le_trans start forward) (domain b) (fun i later lim => child i (Nat.lt_of_le_of_lt forward later) lim)
    apply (equations.primary q facts (Nat.le_trans past forward) (domain b)).trans
    exact primary_projection s.inputs.effects s.flags (s.readers.condition s.policy.mode) (booleanLeaf.eval (s.leaves out))
      (models.read .condition) facts (reached_flags_zero facts) leaf (fun _ _ => reached_flags_unrefined)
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
    apply boolean_from s tables equations verified (Nat.le_trans start forward) forward domain
    intro i later b
    exact child i flow (Nat.lt_of_le_of_lt forward later) ⟨domain.1, b, domain.2.2.1, rfl⟩
  exact (Workers.worker_condition_from verified equations.toDefinitions atOrAfter legal).trans
    (congrArg (project s.inputs.effects facts) (s.unfold_condition facts legal.2.1).symm)

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
