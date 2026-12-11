module

public import Silver.PredicateConditionAdmission

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Predicate ScalarExpression

/-- The two scalar flags consulted by an initializer read. Staticness
also determines whether a new constant can be used in a static bound. -/
structure ReaderFlags (names : ScalarExpression.Environment) (static refinable : Integer.Mutability) : Prop where
  static_eq : ScalarMetadata.staticness names = static
  refinable_eq : ScalarMetadata.refinable names names.length = refinable

private def flag (select : Binding → Bool) (names : ScalarExpression.Environment) (i : Nat) : Bool :=
  decide (0 < i ∧ i ≤ names.length) && select (binding names i)

private theorem flag_append (select : Binding → Bool) (names : ScalarExpression.Environment) (item : Binding) :
    flag select (names ++ [item]) = Integer.put (flag select names) (names.length + 1) (select item) := by
  funext i
  by_cases newest : i = names.length + 1
  · subst i
    simp [flag, Integer.put, binding_append_new]
  · by_cases old : 0 < i ∧ i ≤ names.length
    · have inside : 0 < i ∧ i ≤ names.length + 1 := by omega
      simp only [flag, List.length_append, List.length_singleton, old, inside,
        binding_append_old names item i old.1 old.2, Integer.put, newest, ite_false]
    · have outside : ¬(0 < i ∧ i ≤ names.length + 1) := by omega
      simp [flag, Integer.put, old, outside, newest]

private theorem refinable_flags (names : ScalarExpression.Environment) :
    ScalarMetadata.refinable names names.length =
      flag (fun item => item.mutable || decide (item.bounds.lower < item.bounds.upper)) names := by
  funext i
  by_cases inside : 0 < i ∧ i ≤ names.length
  · simp [ScalarMetadata.refinable, ScalarMetadata.readsFlowBounds, flag, inside, Nat.not_lt.mpr inside.2]
  · simp [ScalarMetadata.refinable, flag, inside]

theorem ReaderFlags.empty : ReaderFlags [] Integer.immutable Integer.immutable := by
  constructor <;> funext i <;> simp [ScalarMetadata.staticness, ScalarMetadata.refinable, Integer.immutable] <;> omega

theorem ReaderFlags.append {names static refinable} (prior : ReaderFlags names static refinable) (item : Binding) :
    ReaderFlags (names ++ [item]) (Integer.put static (names.length + 1) item.isStatic)
      (Integer.put refinable (names.length + 1) (item.mutable || decide (item.bounds.lower < item.bounds.upper))) := by
  constructor
  · rw [← prior.static_eq]
    exact flag_append (·.isStatic) names item
  · rw [← prior.refinable_eq, refinable_flags, refinable_flags]
    exact flag_append _ names item

/-- A stored array may cover a high physical cell. Only scalar binding
indices can have a refinement flag at declaration entry. -/
theorem ReaderFlags.analysis {names static refinable} (stored : ReaderFlags names static refinable)
    (arrays : ArrayBindings.Metadata) (bounded : names.length ≤ ArrayBindings.scalarLimit) :
    let a := ArrayViews.analysis arrays (ScalarMetadata.analysis names names.length)
    a.static = static ∧ a.refinable = refinable := by
  refine ⟨stored.static_eq, ?_⟩
  rw [← stored.refinable_eq]
  change ArrayBindings.refinability _ (ScalarMetadata.refinable names names.length) = _
  funext i
  by_cases low : i ≤ ArrayBindings.scalarLimit
  · exact ArrayBindings.refinability_scalar _ _ low
  · have outside : ¬(0 < i ∧ i ≤ names.length) := by omega
    simp [ArrayBindings.refinability, ScalarMetadata.refinable, outside]

end Silver.ScalarFunctions.Initializers
