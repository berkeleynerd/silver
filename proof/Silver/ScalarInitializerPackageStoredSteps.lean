module

public import Silver.ScalarInitializerPackageStored

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageStored
open Occurrence Predicate Packages ApplicationPackageFrameLayout ApplicationPackageInitializers
open PackageFlags

/-- The native scalar append stores precisely the current initializer range,
constant-static flag and declared range. The semantic address is its original
source byte, independently of the retained row's compact slot. -/
theorem Stored.integer {bound info ctx native before} (stored : Stored bound info ctx native before)
    (row : ScalarExpression.Binding) (rhs : IntegerOperand) (caller : Caller)
    (inside : row.first ≤ bound)
    (fresh : ∀ old ∈ native.scalarNames, old.first ≠ row.first)
    (localRow : rowAddress info .integer (scalarReference row) = .local row.first)
    (static : row.isStatic = (!row.mutable && rhs.isStatic caller.analysis.static)) :
    Stored bound info ctx
      {native with scalarNames := native.scalarNames ++ [row], declarationCount := native.scalarNames.length + 1}
      ((Target.integer row.first row.mutable row.declaredBounds).installFacts before caller rhs row.bounds) := by
  refine ⟨stored.arrays, ?_, stored.arguments, stored.texts, ?_, ?_, ?_, ?_, ?_, ?_,
    stored.initializedRows, stored.initializedBound, stored.mutableRows, stored.mutableBound⟩
  · simp only [List.length_append, List.length_singleton]
  · exact stored.ranges.append_local fresh localRow
  · exact stored.rangesBound.put_local row.bounds inside
  · change Rows info .integer scalarReference (·.isStatic) ctx.globals.static
      (Integer.put before.scalars.static row.first (!row.mutable && rhs.isStatic caller.analysis.static)) _
    rw [← static]
    exact stored.staticRows.append row fresh localRow
  · change Bounded bound (Integer.put before.scalars.static row.first _)
    exact stored.staticBound.put inside _
  · exact stored.refinableRows.append row fresh localRow
  · exact stored.refinableBound.put inside _

/-- A local Boolean keeps no predicate relation; initialization and write
permission follow its source identity through the same compact-table append. -/
theorem Stored.boolean {bound info ctx native before} (stored : Stored bound info ctx native before)
    (row : BooleanBindings.Binding) (rhs : BooleanOperand) (caller : Caller)
    (inside : row.first ≤ bound)
    (fresh : ∀ old ∈ native.booleanNames, old.first ≠ row.first)
    (localRow : rowAddress info .boolean (booleanReference row) = .local row.first) :
    Stored bound info ctx {native with booleanNames := native.booleanNames ++ [row]}
      ((Target.boolean row.first row.mutable).installFacts before caller rhs ()) := by
  refine ⟨stored.arrays, stored.declarations, stored.arguments, stored.texts,
    stored.ranges, stored.rangesBound, stored.staticRows, stored.staticBound,
    stored.refinableRows, stored.refinableBound, ?_, ?_, ?_, ?_⟩
  · exact stored.initializedRows.append row fresh localRow
  · exact stored.initializedBound.put inside true
  · exact stored.mutableRows.append row fresh localRow
  · exact stored.mutableBound.put inside row.mutable

end Silver.ScalarFunctions.Initializers.PackageStored
