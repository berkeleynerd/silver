module

public import Silver.ScalarInitializerPackageStoredSteps
public import Silver.ScalarInitializerPackageObjectValues

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Occurrence Predicate Compose Packages PackageFlags PackageStored ApplicationPackageFrameLayout

attribute [local irreducible] scalarValue booleanValue

/-- The original scalar append installs the observed initializer bounds and
static flag at its source identity. This connects the complete native step to
the stored-reader invariant used by the next declaration. -/
theorem scalar_stored {bound info ctx before} {calls : Calls} {s out : Frame}
    (stored : Stored bound info ctx (initializationContext s.result.object.frame s.first s.last) before)
    (append : calls.base.appendScalar = fun names row => names ++ [row])
    (rhs : IntegerOperand) (caller : Caller)
    (static : (scalarValue calls s).isStatic = rhs.isStatic caller.analysis.static)
    (inside : s.first ≤ bound)
    (fresh : ∀ old ∈ s.result.object.frame.scalarNames, old.first ≠ s.first)
    (localRow : rowAddress info .integer ⟨s.first, s.last, 0, 0⟩ = .local s.first)
    (read : scalarStep calls s = some out) :
    Stored bound info ctx (initializationContext out.result.object.frame s.first s.last)
      ((Target.integer s.first (decide (s.constantEnd = 0)) s.constraint.bounds).installFacts before caller rhs
        (scalarValue calls s).bounds) := by
  dsimp only [scalarStep] at read
  split at read
  · contradiction
  · cases read
    rw [append]
    let row : ScalarExpression.Binding := ⟨s.first, s.last, (scalarValue calls s).bounds,
      decide (s.constantEnd ≠ 0) && (scalarValue calls s).isStatic,
      s.constraint.bounds, decide (s.constantEnd = 0), 0, 0⟩
    have flag : row.isStatic = (!row.mutable && rhs.isStatic caller.analysis.static) := by
      simp only [row, static, ne_eq, decide_not]
    have next := stored.integer row rhs caller inside fresh localRow flag
    simpa only [row, initializationContext, contextOf, contextFor, List.length_append, List.length_singleton] using next

/-- Boolean local installation retains the actual runtime initializer in its
semantic row. The native Boolean_Value field is a placeholder for locals and
does not become a claimed concrete snapshot. -/
theorem boolean_stored {bound info ctx before} {calls : Calls} {s out : Frame}
    (stored : Stored bound info ctx (initializationContext s.result.object.frame s.first s.last) before)
    (rhs : BooleanOperand) (caller : Caller) (localObject : s.localObject = true)
    (inside : s.first ≤ bound)
    (fresh : ∀ old ∈ s.result.object.frame.booleanNames, old.first ≠ s.first)
    (localRow : rowAddress info .boolean ⟨s.first, s.last, 0, 0⟩ = .local s.first)
    (read : booleanStep calls s = some out) :
    Stored bound info ctx (initializationContext out.result.object.frame s.first s.last)
      ((Target.boolean s.first (decide (s.constantEnd = 0))).installFacts before caller rhs ()) := by
  dsimp only [booleanStep] at read
  rw [localObject] at read
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at read
  split at read
  · contradiction
  · cases read
    let row : BooleanBindings.Binding := ⟨s.first, s.last, decide (s.constantEnd = 0),
      0, 0, false, s.result.object.booleanValue⟩
    have next := stored.boolean row rhs caller inside fresh localRow
    simpa only [row, initializationContext, contextOf, contextFor] using next

end Silver.ScalarFunctions.Initializers.PackageObjectNative
