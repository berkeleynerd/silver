module

public import Silver.PackageBindingsCompletionFacts
public import Silver.ScalarExpressionFunctionPackageRoutineFrames
public import Silver.ScalarExpressionFunctionPackageInitialFrame
public import Silver.ScalarExpressionFunctionPackageSpecification

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageRoutineSources

/-- The original package header and private-state declaration loop put the
first routine cursor inside the original package body. -/
theorem UnitHistory.routines_start {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result)
    (valid : sources.Valid)
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (accepted : specification.exports.position ≠ 0) :
    (sources.units .packageBody).first ≤ history.routinesStart.globals.position := by
  have entry := source_state_entry_positions reader (run expression routines) sources valid specified accepted history.entered
  exact Nat.le_trans (Nat.le_of_lt entry.2.2) history.declarations.cursor_order.1

/-- Starting only from the actual specification/body histories and executable
wrapper checks, recover every routine frame and the final native metadata
types. The final types are a conclusion, not an input to the initial frame. -/
theorem UnitHistory.physical_frames {sources : ApplicationUnits.Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells primitives specification result}
    (history : UnitHistory reader (Initializers.MainPhysical.expression (.packed sources .packageBody))
      (Mixed.ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) length reader cells primitives)
      sources specification result)
    (valid : sources.Valid)
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (accepted : specification.exports.position ≠ 0)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) specification.exports = true)
    (complete : PackageBindings.completeMetadata ⟨1, sources.pool.take sources.used⟩ result.info = true) :
    result.info.Typed ∧ ∀ row ∈ history.rows,
      RoutineFrameFacts (sources.prefix .packageSpecification) specification.exports.scalarNames
        (sources.prefix .packageBody) row.before.globals row.before.info ∧
      RoutineFrameFacts (sources.prefix .packageSpecification) specification.exports.scalarNames
        (sources.prefix .packageBody) row.result.globals row.result.info ∧
      (sources.units .packageBody).first ≤ row.before.globals.position := by
  have domains := history.original_domains valid specified guard
  have initial := history.initial_frame valid specified accepted domains.2.2.1 domains.2.2.2 complete
  exact routine_source_frames (file := .packed sources .packageBody)
    (base := mixedUnitCalls reader (Initializers.MainPhysical.expression (.packed sources .packageBody))
      (Mixed.ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) length reader cells primitives))
    valid (specification_prefix_valid sources valid .packageBody)
    history.completions initial (history.routines_start valid specified accepted)

/-- The state schema supplied to the first callable constructor follows from
the final executable metadata guard and the source-preserved state table. -/
theorem UnitHistory.physical_schema {sources : ApplicationUnits.Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells primitives specification result}
    (history : UnitHistory reader (Initializers.MainPhysical.expression (.packed sources .packageBody))
      (Mixed.ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) length reader cells primitives)
      sources specification result)
    (valid : sources.Valid)
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (accepted : specification.exports.position ≠ 0)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) specification.exports = true)
    (complete : PackageBindings.completeMetadata ⟨1, sources.pool.take sources.used⟩ result.info = true) :
    history.routinesStart.info.stateSchema.Valid := by
  have typed := (history.physical_frames valid specified accepted guard complete).1
  have schema := result.info.stateSchema_valid typed (PackageBindings.completeMetadata_valid complete)
  have tables := (source_history
    (base := mixedUnitCalls reader (Initializers.MainPhysical.expression (.packed sources .packageBody))
      (Mixed.ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) length reader cells primitives))
    history.completions).1.states
  rw [state_schema_equal tables] at schema
  exact schema

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
