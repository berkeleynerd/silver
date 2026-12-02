module

public import Silver.ScalarExpressionFunctionPackagePrefixFold
public import Silver.ScalarControlPackageLibrary

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageRoutineSources

/-- Construct the entire callable environment from the original specification,
private-state and completion histories. Both completion forms extend the same
prefix, and every ordinary invocation is the executed original routine. -/
theorem UnitHistory.physical_prefix {sources : ApplicationUnits.Bundle}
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
    ∃ final library, PrefixFacts result.info final library ∧ final.locals = [] := by
  let file : OriginalFile := .packed sources .packageBody
  let expression : RunExpression := Initializers.MainPhysical.expression file
  let routines : OrdinaryCalls := Mixed.ControlNative.PackageBody.ordinaryCalls file length reader cells primitives
  let base := mixedUnitCalls reader expression routines
  have original : file.Valid := valid
  obtain ⟨first, last, rows, _, frame, order, empty, _, inventory, scalars, _, _⟩ :=
    history.specification_inventory valid specified accepted
  have specValid := specification_prefix_valid sources valid .packageSpecification
  have size := specification_prefix_valid sources valid .packageBody
  have frames := history.physical_frames valid specified accepted guard complete
  have schema := history.physical_schema valid specified accepted guard complete
  apply routine_prefix_fold (base := base) history.completions ?_ (history.initial_prefix specified accepted) rfl
  intro row member p library prior noLocals
  obtain ⟨offset, atRow⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨earlier, parsed, advanced⟩ := (source_history (base := base) history.completions).2 offset row atRow
  have parsedRow : run expression routines file.prefixBytes row.before.globals row.before.info = row.result := parsed
  have rowSchema : row.before.info.stateSchema.Valid := by
    rw [state_schema_equal earlier.states]
    exact schema
  have rowFrame : RoutineFrameFacts (sources.prefix .packageSpecification) last.exports.scalarNames
      file.prefixBytes row.before.globals row.before.info := by
    rw [scalars]
    exact (frames.2 row member).1
  have start := (frames.2 row member).2.2
  have positive : (run expression routines file.prefixBytes row.before.globals row.before.info).globals.position ≠ 0 := by
    rw [parsedRow]
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
  by_cases chosen : selected file.prefixBytes (packageHeader file.prefixBytes row.before.globals row.before.info)
  · have next := physical_expression_prefix (file := file) inventory specValid frame order empty original size rowFrame rowSchema
      prior noLocals routines start chosen positive
    change ∃ next ordinary, PrefixFacts (run expression routines file.prefixBytes row.before.globals row.before.info).info
      next ordinary ∧ next.locals = [] at next
    simpa only [parsedRow] using next
  · obtain ⟨i, original, next, _, _⟩ := Mixed.ControlNative.PackageBody.physical_ordinary_library
      (file := file) (expression := expression) inventory specValid frame order empty original size rowFrame rowSchema
      prior noLocals start chosen positive
    rw [parsedRow] at next
    exact ⟨_, _, next, noLocals⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
