module

public import Silver.ApplicationPackageRoutineInitialization
public import Silver.PackageInitializerPhases
public import Silver.ApplicationPackageConstantSeedValues

@[expose] public section

/-! Loading already elaborated immutable constants into an invocation frame.
Every value is connected separately to its original initializer syntax and
evaluation. Snapshot loads do not replace the raw initializer obligations. -/
namespace Silver.ApplicationPackageInitializers
open Compose Predicate Packages ApplicationPackageDeclarations ApplicationPackageFrameLayout

theorem constant_seeds_bound {bound : Nat} {ranges : SharedRanges} {seeds : List ConstantSeed}
    (prior : LocalRangesBound bound ranges)
    (inside : ∀ seed ∈ seeds, seed.identity ≤ bound) :
    LocalRangesBound bound (initializerDomains ranges (seeds.map ConstantSeed.initializer)) := by
  induction seeds generalizing ranges with
  | nil => exact prior
  | cons seed rest ih =>
    apply ih (inside := fun next member => inside next (List.mem_cons_of_mem _ member))
    cases seed with
    | integer identity value =>
      exact LocalRangesBound.put_local (.singleton value) prior (inside _ List.mem_cons_self)
    | boolean identity value => exact prior

/-- The loaded scalar is the value of the original initializer on every
elaboration store in its full source domain. Its syntax and intermediate
obligations remain explicit, independent of the constant load's own check. -/
theorem ValueCalls.scalar_constant_seed {text : Source} {base : ParserState} {first last : Nat}
    {out : ObjectResult} (calls : ValueCalls text base first last out)
    (kind : out.mark.kind = .integer) (singleton : out.initialBounds.lower = out.initialBounds.upper) :
    ∃ expression,
      ScalarExpression.sourceSyntaxAt text base.scalarNames [] first last true out.initFirst
        ⟨out.initAfter, expression⟩ ∧
      Integer.discharged (expression.obligations (ScalarExpression.ranges base.scalarNames)) = true ∧
      (ConstantSeed.integer out.name.first out.initialBounds.lower).Valid ∧
      (∀ integers, Integer.Fits (ScalarExpression.ranges base.scalarNames) integers →
        ScalarFunctions.Value.integer (expression.evaluate integers) =
          (ConstantSeed.integer out.name.first out.initialBounds.lower).value) ∧
      Integer.Interval.singleton out.initialBounds.lower = out.initialBounds := by
  obtain ⟨expression, reading, inferred, discharged, _, _⟩ := calls.scalar_inventory kind
  refine ⟨expression, ?_, discharged, (Integer.Expr.infer_bounded inferred).1, ?_, ?_⟩
  · simpa only [(calls.scalar kind).1] using reading.grammar
  · intro integers fitting
    exact congrArg ScalarFunctions.Value.integer
      (BooleanElaboration.singleton_infer_value inferred fitting singleton)
  · exact congrArg (Integer.Interval.mk out.initialBounds.lower) singleton

end Silver.ApplicationPackageInitializers
