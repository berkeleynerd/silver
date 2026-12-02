module

public import Silver.PredicateNativeScalarHelpers
public import Silver.ScalarCallConditionNativeScalarRelation
public import Silver.ScalarInitializerOperandReading
public import Silver.ScalarOutputEmbeddedText

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarReadEffects ScalarExpression.Native

/-- Physical cells distinguish static singleton expressions from dynamic
singletons. The flag comes from the parsed operand that inferred these bounds. -/
structure ScalarReading {text : Source} (g : Grammar text IntegerOperand) (origin : ReadEffects.Context)
    (bodies : Bodies) (flow : Flow) (p : Nat) (v : Parsed IntegerOperand) (raw : FullResult) : Prop
    extends OutputStatement.IntegerAt g origin bodies flow p v raw where
  staticFlag : raw.isStatic = v.value.term.isStatic origin.names.analysis.static

theorem scalar_reading {text : Source} (g : Grammar text IntegerOperand) (origin : ReadEffects.Context)
    (bodies : Bodies) (flow : Flow) (p : Nat) (bound : p ≤ text.length + 1) (zero : flow.scalars 0 = none)
    (ok : (integerResult origin bodies flow (g.read p)).after ≠ 0) :
    ∃ v, ScalarReading g origin bodies flow p v (integerResult origin bodies flow (g.read p)) := by
  obtain ⟨v, source⟩ := OutputStatement.integer_at g origin bodies flow bound ok
  have parsed := (g.recognizes bound).mpr source.source
  have cursor : v.after ≠ 0 := source.cursor ▸ ok
  have counted : v.value.term.readCount ≤ ScalarExpression.maxOperands := by
    apply Nat.le_of_not_gt
    intro excess
    have outside : v.after = 0 ∨ v.value.term.readCount > ScalarExpression.maxOperands :=
      Or.inr excess
    exact ok (by rw [parsed, integerResult, ite_eq_left outside]; rfl)
  have read := integerResult_read origin bodies flow v _ cursor counted source.inferred
  rw [← parsed] at read
  refine ⟨v, source, ?_⟩
  exact (congrArg (fun result : FullResult => result.isStatic) read).trans
    (Initializers.OperandReading.mixed_static origin.names.scalarNames v.value.term zero source.inferred)

def fromScalarCondition (v : Native.ScalarHelpers.FullCondition) : Result :=
  ⟨v.count, v.toConditionResult, v.reads⟩

/-- The physical helper consumes the independent full results from the two
original spans. The resulting Boolean term joins both call tables. -/
theorem scalar_pair_fields {text : Source} (c : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (watch : WatchedObject) (g : Grammar text IntegerOperand) (model : ActiveFlow → Flow)
    (bodies : Bodies) (calls : Native.ScalarHelpers.Calls) (prim : Native.ScalarHelpers.PrimitiveMeaning calls)
    (defs : Native.ScalarHelpers.DefinitionEquations calls) (textValid : Compose.Expressions.ValidText text)
    (contextValid : Native.ValidContext text c) (facts : ActiveFlow) (valid : Native.ValidFlow c facts)
    {p q : Nat} (pBound : p ≤ text.length + 1) (qBound : q ≤ text.length + 1)
    {left right : Parsed IntegerOperand} {l r : FullResult} (op : Comparison)
    (a : ScalarReading g ⟨c.model, catalog, watch⟩ bodies (model facts) p left l)
    (b : ScalarReading g ⟨c.model, catalog, watch⟩ bodies (model facts) q right r)
    (lt : bareTarget text c.model p l.after = operandTarget c.model left.value.term)
    (rt : bareTarget text c.model q r.after = operandTarget c.model right.value.term) :
    fromScalarCondition (Native.ScalarHelpers.fullScalarCondition calls text c p q facts l r op) =
      project ⟨c.model, catalog, watch⟩ facts (scalarPair c.model model bodies facts op left right) := by
  have leftEnd : l.after ≤ text.length + 1 := by rw [a.cursor]; exact (g.bounds pBound a.source).2
  have rightEnd : r.after ≤ text.length + 1 := by rw [b.cursor]; exact (g.bounds qBound b.source).2
  have physical := Native.ScalarHelpers.full_scalar_meaning prim defs text textValid c contextValid p q
    pBound qBound facts valid l r leftEnd rightEnd op
    (OutputStatement.inferred_bounded a.inferred) (OutputStatement.inferred_bounded b.inferred)
  let native := Predicate.scalarCondition text c.model p q facts l.toResult r.toResult op
  have yes : native.whenTrue = comparisonBranch c.model facts op.toInteger left.value.term right.value.term l.bounds r.bounds true :=
    physical_scalar_branch text c.model p q facts l.toResult r.toResult op left.value.term right.value.term true lt rt a.staticFlag b.staticFlag
  have no : native.whenFalse = comparisonBranch c.model facts op.toInteger left.value.term right.value.term l.bounds r.bounds false :=
    physical_scalar_branch text c.model p q facts l.toResult r.toResult op left.value.term right.value.term false lt rt a.staticFlag b.staticFlag
  let reading : ConditionReading := ⟨left.binary (.scalarCompare op.toInteger) right, native.whenTrue, native.whenFalse⟩
  have selected : scalarPair c.model model bodies facts op left right = some reading := by
    apply Option.bind_eq_some_iff.mpr
    refine ⟨l.bounds, a.inferred, Option.bind_eq_some_iff.mpr ⟨r.bounds, b.inferred, ?_⟩⟩
    simp only [reading, yes, no]
  have value : native = reading.result := by
    change native = ⟨right.after, native.whenTrue, native.whenFalse⟩
    have finish : native.after = right.after := b.cursor
    rw [← finish]
  have reads : unionReads l.reads r.reads = effects ⟨c.model, catalog, watch⟩ reading := by
    rw [a.mask, b.mask]
    exact (effects_scalar _ _ _ _ _ _).symm
  rw [physical, selected]
  change (⟨facts.count, native, unionReads l.reads r.reads⟩ : Result) = ⟨facts.count, reading.result, effects _ reading⟩
  rw [value, reads]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
