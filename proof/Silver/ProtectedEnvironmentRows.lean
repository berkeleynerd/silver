module

public import Silver.ProtectedEnvironmentLibrary

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
open Compose Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions ExpressionFunctions.PackageNative
open ApplicationAdmission ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageRoutineSources
open ProtectedObjects EnvironmentTrace

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {reading : Reading ctx sources}

abbrev fileOf (_reading : Reading ctx sources) := OriginalFile.packed sources .packageBody

abbrev completionOf (reading : Reading ctx sources) :=
  PackageReaders.completionCalls reading.fileOf (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary

abbrev declarationOf (reading : Reading ctx sources) :=
  ControlNative.PackageBody.ordinaryCalls reading.fileOf (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary

abbrev libraryRow (reading : Reading ctx sources) :=
  OrdinaryRuntime.LibraryRow ctx.physical.toPhysicalWorkers reading.fileOf reading.completionOf reading.declarationOf
    (sources.prefix .packageSpecification) reading.program.specification reading.original.inventory.specified.seeds

def WrapperEdges (reading : Reading ctx sources) : Prop :=
  ∀ {row : RoutineRead}, row ∈ reading.program.sourceSuffix.rows →
    ∀ {i : OrdinaryRuntime.Installation} {env : Statements.Environment},
      i.Original ctx.physical.toPhysicalWorkers reading.fileOf reading.completionOf reading.declarationOf
        row.before.globals row.before.info (sources.prefix .packageSpecification) reading.program.specification
        reading.original.inventory.specified.seeds env row.result →
      (∀ output ∈ i.code.init.outputs, Locking.ExpressionEdges reading.metadata
        (.routine row.result.info.completed) output.input.value) ∧
        Locking.BlockEdges reading.metadata (.routine row.result.info.completed) i.code.statements

theorem PriorTo.advance {p lib row rows next after}
    (prior : reading.PriorTo p lib (row :: rows)) (step : reading.libraryRow row p lib next after) :
    reading.PriorTo next after rows := by
  obtain ⟨earlier, same, previous⟩ := prior
  exact ⟨earlier ++ [row], by rw [same, List.append_assoc]; rfl, previous.snoc step⟩

/-- The private schema, action boundary and next procedure ordinal are
read off the same ordinary completion and preserved in the final graph. -/
theorem row_domain {p lib row next after} (source : reading.libraryRow row p lib next after)
    (member : row ∈ reading.program.sourceSuffix.rows) :
    let h := ExpressionFunctions.packageHeader reading.fileOf.prefixBytes row.before.globals row.before.info
    h.signature.info.Typed ∧ row.before.info.stateSchema = reading.program.body.info.stateSchema ∧
    h.signature.info.protectedRoutineCount = reading.metadata.protectedRoutineCount ∧
    row.result.info.completed = lib.environment.signatures.length + 1 ∧
    Locking.holds reading.metadata (.routine row.result.info.completed) = false := by
  let file := reading.fileOf
  let h := ExpressionFunctions.packageHeader file.prefixBytes row.before.globals row.before.info
  have rowSource := ((reading.program.suffix_sources reading.valid).2 row member).1
  have typed := readSignature_completion_typed (specification_prefix_valid sources reading.valid .packageBody)
    row.before.globals rowSource.reader row.before.info rowSource.typed
  have retained := OrdinarySource.current_routine_prefixes
    (base := PackageReaders.unitCalls file (bodyLength reading.represented)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
    (expression := MainPhysical.expression file) (calls := reading.completionOf)
    reading.program.sourceSuffix.completions row member
  have kept := congrArg PackageBindings.Metadata.protectedRoutineCount
    (readSignature_exec file.prefixBytes row.before.globals row.before.info true).retains_fields
  have boundary : h.signature.info.protectedRoutineCount = row.before.info.protectedRoutineCount := by
    change (readSignature file.prefixBytes row.before.globals row.before.info true).info.protectedRoutineCount = _
    simpa only [SignatureStates.unchangedFields] using kept
  have scope := boundary.trans (retained.routineScope.symm.trans reading.metadata_source.2.2.2.1.symm)
  obtain ⟨_, room, advanced⟩ := reading.program.sourceSuffix.completions.readings row member
  have count : lib.environment.signatures.length = row.before.info.completed := by
    rw [source.prior.localOn.footprints.1, List.length_map, source.prior.members,
      ApplicationPackageCalls.completedEnvironment, List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt room)]
  have live : (Completion.run (MainPhysical.expression file) reading.completionOf file.prefixBytes
      row.before.globals row.before.info).globals.position ≠ 0 := by
    rw [source.completed]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
  have advance := (Completion.accepted_tables live).1
  rw [source.completed] at advance
  refine ⟨typed, (state_schema_equal retained.states).symm, scope, by rw [count, advance], ?_⟩
  have outside : decide (row.before.info.completed + 1 ≤ h.signature.info.protectedRoutineCount) = false :=
    source.outside
  simp only [Locking.holds, advance, ← scope, decide_eq_false_iff_not] at outside ⊢
  exact fun violation => outside violation.2

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading
