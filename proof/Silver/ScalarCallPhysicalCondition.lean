module

public import Silver.ScalarCallPhysicalInputs

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Predicate ScalarExpression ScalarExpression.Native OutputReader

variable {file : OriginalFile}

/-- Current literal condition and tail bodies, and the three Boolean model
bodies calling their physical scalar readers. -/
structure ConditionBodies (s : Site file) (a : FlatReader.Physical) (user : FlatReader.UserCall)
    (models : Workers.Models) : Prop extends Workers.Definitions s.inputs models,
      BooleanEquationsFrom s models (booleanLeaf.eval (physicalLeaves a user)) 0

/-- The relation branches may inspect the left Integer at their own cursor;
other Integer operands lie in the same bounded suffix. The Boolean alternative
is supplied by the interpretation of its own native model declarations. -/
def Site.RelationsFromIntegers (s : Site file) (a : FlatReader.Physical) (models : Workers.Models) : Prop :=
  ∀ p facts, file.first ≤ p → s.inputs.outputDomain p facts facts.count →
    (∀ q, p ≤ q → q ≤ file.prefixBytes.length + 1 → s.IntegerAt a facts q) →
    models.read .booleanRelation s.inputs.frame p facts = project s.inputs.effects facts ((s.option .boolean).read facts p) →
    models.read .relation s.inputs.frame p facts = project s.inputs.effects facts (s.relations.read facts p)

attribute [local irreducible] reachedSource selectedBodies

/-- The worker keeps the actual flows selected by every short-circuit
operator. Its current relation can use Integer at the same cursor; each
grouped Boolean operand and every recursive call actual advances. -/
theorem physical_condition_step (s : Site file) (tables : Tables s)
    (a : FlatReader.Physical) (user : FlatReader.UserCall) (models : Workers.Models) (out : Workers.Outputs)
    (bodies : ConditionBodies s a user models) (verified : Workers.Refinement models out)
    (relations : s.RelationsFromIntegers a models) {p : Nat} (start : file.first ≤ p)
    (calls : ∀ q f, p ≤ q → s.inputs.outputDomain q f f.count → s.CallBody a out user f q .boolean)
    (integers : ∀ q f mode, p ≤ q → s.inputs.outputDomain q f f.count → (s.inMode mode).IntegerAt a f q)
    (children : ∀ q f, p < q → s.inputs.outputDomain q f f.count → s.ConditionAt out f q)
    (facts : ActiveFlow) (legal : s.inputs.outputDomain p facts facts.count) :
    s.ConditionAt out facts p := by
  have atOrAfter : Workers.RelationFrom s.inputs models s.relations p := by
    intro q f forward domain
    have allowed {i : Nat} (bound : i ≤ file.prefixBytes.length + 1) : s.inputs.outputDomain i f f.count :=
      ⟨domain.1, bound, domain.2.2.1, rfl⟩
    apply relations q f (Nat.le_trans start forward) domain
    · intro i later bound
      exact integers i f s.policy.mode (Nat.le_trans forward later) (allowed bound)
    · apply boolean_from_leaf s (booleanLeaf.eval (physicalLeaves a user)) bodies.toBooleanEquationsFrom
        verified (Nat.zero_le _) domain
      · intro r after bound
        have past := Nat.le_trans forward after
        apply physical_leaf_at s tables a out user (Nat.le_trans start past) (allowed bound) (calls r f past (allowed bound))
        · intro i later endAt
          exact integers i f .noElements (Nat.le_trans past (Nat.le_of_lt later)) (allowed endAt)
        · intro i later endAt
          have advances := Nat.lt_of_le_of_lt past later
          exact ⟨integers i f s.policy.mode (Nat.le_of_lt advances) (allowed endAt), children i f advances (allowed endAt)⟩
      · intro i later bound
        exact children i f (Nat.lt_of_le_of_lt forward later) (allowed bound)
  exact (Workers.worker_condition_from verified bodies.toDefinitions atOrAfter legal).trans
    (congrArg (project s.inputs.effects facts) (s.unfold_condition facts legal.2.1).symm)

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
