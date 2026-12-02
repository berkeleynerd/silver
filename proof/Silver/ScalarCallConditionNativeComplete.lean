module

public import Silver.ScalarCallConditionNativeRouted
public import Silver.ScalarCallConditionNativeActuals
public import Silver.ScalarCallConditionNativeSlots

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Compose Predicate PackageBindings ScalarReadEffects

variable {file : OriginalFile}

/-- Use the executable condition worker at Boolean actuals of a function.
All other actual branches use their own original input helpers. -/
noncomputable def Site.actuals (s : Site file) (out : Workers.Outputs) (f : ActiveFlow) : NativeInput.Calls :=
  { NativeInput.callsAt file s.context.model s.catalog s.policy f s.model s.bodies s.lengths with
    boolean := fun q => let r := out.read .condition s.inputs q f f.count; (r.value, r.reads) }

noncomputable def Site.leaves (s : Site file) (out : Workers.Outputs) : BooleanLeafCalls where
  integer := fun _ _ q f _ policy _ => integerResult s.inputs.effects s.bodies (s.model f) ((s.readers.integer policy.mode f).read q)
  user := fun _ p f kind => UserCall.implementation.eval file s.context.model s.catalog s.policy.mask s.policy.watch p kind
    (NativeInput.implementation.eval (s.actuals out f))

/-- The original callable, array and scalar tables for this source/read mode.
The two flow properties concern physical storage and its reserved zero slot. -/
structure Tables (s : Site file) : Prop where
  ready : ReachedContext (file := file) s.context.model s.model s.bodies s.lengths
  locals : catalogSignatures s.catalog.locals s.context.model.arrayTypes = s.definitions.map Definition.signature
  packages : s.packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment s.catalog.library
  arrays : s.context.model.ArraysReady file.prefixBytes
  zero : ∀ f, Native.ValidFlow s.context f → (s.model f).scalars 0 = none
  ranges : ∀ f, Native.ValidFlow s.context f → ∀ item ∈ s.context.model.arrayNames,
    item.typeId ≠ 0 → NamedArrayParameters.componentIntervalsFit item.viewDescriptor (s.model f).scalars = true

/-- Literal body interpretations at a legal invocation. Each recursive call
uses its own native model or executable worker and the original incoming flow. -/
structure Equations (s : Site file) (helpers : Native.ScalarHelpers.Calls) (models : Workers.Models)
    (out : Workers.Outputs) : Prop extends Workers.Definitions s.inputs models where
  relation : ∀ p f, s.inputs.outputDomain p f f.count → models.read .relation s.inputs.frame p f =
    relationBody.eval (s.calls helpers) (models.read .booleanRelation) s.inputs.frame p f
  boolean : ∀ p f, s.inputs.outputDomain p f f.count → models.read .booleanRelation s.inputs.frame p f =
    booleanRelationBody.eval (models.read .booleanFactor) s.inputs.frame p f
  factor : ∀ p f, s.inputs.outputDomain p f f.count → models.read .booleanFactor s.inputs.frame p f =
    factorBody.eval (models.read .primary) s.inputs.frame p f
  primary : ∀ p f, s.inputs.outputDomain p f f.count → models.read .primary s.inputs.frame p f =
    primaryBody.eval (booleanLeaf.eval (s.leaves out)) (models.read .condition) s.inputs.frame p f

private theorem input_at (a : NativeInput.Calls) (booleans : Nat → ConditionResult × ReadEffect)
    (formal : FunctionBindings.Formal) (q : Nat) (same : booleans q = a.boolean q) :
    NativeInput.implementation.eval {a with boolean := booleans} formal q = NativeInput.implementation.eval a formal q := by
  simp only [NativeInput.implementation, NativeInput.Body.eval, NativeInput.Branch.eval, same]

private theorem actual_at (s : Site file) (out : Workers.Outputs) {facts q} (formal : FunctionBindings.Formal)
    (child : out.read .condition s.inputs q facts facts.count =
      project s.inputs.effects facts ((s.readers.condition s.policy.mode).read facts q)) :
    NativeInput.implementation.eval (s.actuals out facts) formal q =
      NativeInput.implementation.eval (NativeInput.callsAt file s.context.model s.catalog s.policy facts s.model s.bodies s.lengths) formal q := by
  apply input_at
  dsimp only
  rw [child]
  change _ = match (s.readers.condition s.policy.mode).read facts q with
    | none => (invalidCondition facts, noReads)
    | some r => (r.result, effects s.inputs.effects r)
  cases h : (s.readers.condition s.policy.mode).read facts q <;> rfl

theorem leaf_at (s : Site file) (tables : Tables s) (out : Workers.Outputs) {facts p}
    (start : file.first ≤ p) (legal : s.inputs.outputDomain p facts facts.count)
    (child : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 → out.read .condition s.inputs q facts facts.count =
      project s.inputs.effects facts ((s.readers.condition s.policy.mode).read facts q)) :
    booleanLeaf.eval (s.leaves out) s.inputs.frame p facts = leafProjection s.inputs.effects (s.flags.read facts p) := by
  let g := (s.readers.atFlow s.context.model s.policy.mask s.model s.bodies facts).input s.policy.mode
  let reference := NativeInput.implementation.eval (NativeInput.callsAt file s.context.model s.catalog s.policy facts s.model s.bodies s.lengths)
  have projected (f q) (bounded : q ≤ file.prefixBytes.length + 1) : reference f q = NativeInput.projected s.inputs.effects (g.read f q) :=
    NativeInput.reached_projection bounded
  have original : s.readers.Valid s.context.model s.model s.bodies := reachedDepth_valid tables.ready _
  have flow := legal.2.2.1
  exact boolean_leaf_projection s.context.model s.cells s.catalog s.policy facts s.model s.capture tables.locals tables.packages
    legal.1.2.2.2.2.1 s.readers original tables.ready.original start legal.2.1 legal.1.1 legal.1.2.2.2.2.2.1
    legal.1.2.1.mask tables.arrays flow.2.compatible flow.1 (tables.ranges facts flow) (s.leaves out) reference
    (fun _ _ _ => rfl) (UserCall.input_suffix s.context.model s.catalog s.policy.mask s.policy.watch g .boolean projected
      (fun f q later b => actual_at s out f (child q later b)) legal.2.1) projected

attribute [local irreducible] reachedSource selectedBodies

private theorem boolean_at (s : Site file) (tables : Tables s) {helpers models out}
    (equations : Equations s helpers models out) (verified : Workers.Refinement models out)
    {facts p} (start : file.first ≤ p) (legal : s.inputs.outputDomain p facts facts.count)
    (child : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 → out.read .condition s.inputs q facts facts.count =
      project s.inputs.effects facts ((s.readers.condition s.policy.mode).read facts q)) :
    models.read .booleanRelation s.inputs.frame p facts = project s.inputs.effects facts ((s.option .boolean).read facts p) := by
  have domain {q : Nat} (b : q ≤ file.prefixBytes.length + 1) : s.inputs.outputDomain q facts facts.count := ⟨legal.1, b, legal.2.2.1, rfl⟩
  have primary (q : Nat) (forward : p ≤ q) (b : q ≤ file.prefixBytes.length + 1) :
      models.read .primary s.inputs.frame q facts = project s.inputs.effects facts (s.primary.read facts q) := by
    have leaf := leaf_at s tables out (Nat.le_trans start forward) (domain b) (fun i later lim => child i (Nat.lt_of_le_of_lt forward later) lim)
    apply (equations.primary q facts (domain b)).trans
    exact primary_projection s.inputs.effects s.flags (s.readers.condition s.policy.mode) (booleanLeaf.eval (s.leaves out))
      (models.read .condition) facts (reached_flags_zero facts) leaf (fun _ _ => reached_flags_unrefined)
      (fun i later lim => (verified.read .condition s.inputs i facts facts.count (domain lim)).2.2.2.1.symm.trans
        (child i (Nat.lt_of_le_of_lt forward later) lim)) b
  apply (equations.boolean p facts legal).trans
  change booleanRelationBody.eval (models.read .booleanFactor) s.inputs.frame p facts = project s.inputs.effects facts
    ((conditionComparisons (conditionFactors s.primary)).read facts p)
  refine boolean_relation_projection (frame := s.inputs.frame) s.inputs.effects (conditionFactors s.primary)
    (models.read .booleanFactor) facts (p := p) ?_ legal.2.1
  intro q forward bound
  exact (equations.factor q facts (domain bound)).trans
    (factor_projection s.inputs.effects s.primary (models.read .primary) facts (fun i qi => primary i (Nat.le_trans forward qi)) bound)

/-- At any original source cursor the executable condition returns exactly the
complete independent reached reading. Groups and Boolean actuals recur at
strictly later source cursors; a logical chain may change both branch flows. -/
theorem worker_condition (s : Site file) (tables : Tables s) (helpers : Native.ScalarHelpers.Calls)
    (primitive : Native.ScalarHelpers.PrimitiveMeaning helpers) (definitions : Native.ScalarHelpers.DefinitionEquations helpers)
    (models : Workers.Models) (out : Workers.Outputs) (equations : Equations s helpers models out)
    (verified : Workers.Refinement models out) (p : Nat) (facts : ActiveFlow) (count : Nat)
    (start : file.first ≤ p) (legal : s.inputs.outputDomain p facts count) :
    out.read .condition s.inputs p facts count = project s.inputs.effects facts ((s.readers.condition s.policy.mode).read facts p) := by
  have atOrAfter : Workers.RelationFrom s.inputs models s.relations p := by
    intro q flow forward domain
    apply (equations.relation q flow domain).trans
    apply relation_projection s helpers primitive definitions tables.ready (models.read .booleanRelation) flow
      (Nat.le_trans start forward) domain (tables.zero flow domain.2.2.1)
    apply boolean_at s tables equations verified (Nat.le_trans start forward) domain
    intro i later b
    exact worker_condition s tables helpers primitive definitions models out equations verified i flow flow.count
      (Nat.le_trans (Nat.le_trans start forward) (Nat.le_of_lt later)) ⟨domain.1, b, domain.2.2.1, rfl⟩
  exact (Workers.worker_condition_from verified equations.toDefinitions atOrAfter legal).trans
    (congrArg (project s.inputs.effects facts) (s.unfold_condition facts legal.2.1).symm)
termination_by file.prefixBytes.length + 1 - p
decreasing_by omega

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
