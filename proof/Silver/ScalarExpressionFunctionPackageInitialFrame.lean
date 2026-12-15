module

public import Silver.ScalarExpressionFunctionPackageUnitHistory
public import Silver.ApplicationPackageRoutineResults
public import Silver.ScalarExpressionFunctionPackageInterface

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate Packages ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageInitializers
open ApplicationPackageRoutineSources ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows
open ApplicationPackageFrameLayout ApplicationPackageExportRows ApplicationPackageRoutineResults

/-- The new completion language retains the existing source-derived initial
routine invariant. Only native representation facts and the original final
metadata check are required; routine safety is not an input. -/
theorem UnitHistory.initial_frame {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result)
    (valid : sources.Valid)
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (specAccepted : specification.exports.position ≠ 0)
    (framed : ReaderFrame (sources.prefix .packageBody) history.routinesStart.globals)
    (typed : history.routinesStart.info.Typed)
    (complete : PackageBindings.completeMetadata ⟨1, sources.pool.take sources.used⟩ result.info = true) :
    RoutineFrameFacts (sources.prefix .packageSpecification) specification.exports.scalarNames
      (sources.prefix .packageBody) history.routinesStart.globals history.routinesStart.info := by
  have initial := history.initial
  have entry := source_state_entry_positions reader (run expression routines) sources valid
    specified specAccepted history.entered
  have specificationTables : Tables specification.exports := specified ▸
    specification_tables (reader := reader) rfl rfl
      (readSpecification_exec reader (sources.prefix .packageSpecification) {units := sources.units})
  have tables := stateHistory_tables (reader := reader) history.declarations (fun _ _ => rfl)
    (unitStart_tables specificationTables history.entered)
  have frame := stateHistory_fields (reader := reader) history.declarations (fun _ _ => rfl) initial.frame
  have origins := ApplicationPackageInitializers.StateObjects.scalar_origins
    (reader := reader) history.declarations (fun _ _ => rfl)
    (show GlobalScalarOrigins specification.exports.scalarNames history.entry.info.states history.entry.globals.scalarNames by
      rw [initial.empty, entry.1]
      exact GlobalScalarOrigins.initial _)
  have declarations := stateHistory_declarations (reader := reader) history.declarations (fun _ _ => rfl)
    initial.frame (initial.empty ▸ StateDeclarations.empty (sources.prefix .packageBody)) initial.ordinaryStates
  have clear := stateHistory_clear (reader := reader) history.declarations (fun _ _ => rfl) initial.frame
    (show GlobalRowsClear (sources.prefix .packageBody) history.entry.info.states (integerRows history.entry.globals) by
      rw [initial.empty]
      exact GlobalRowsClear.emptyStates _ _)
  have source := (source_history (base := mixedUnitCalls reader expression routines) history.completions).1
  have bounded := state_bounds_from_final source.states.symm complete
  have routineTables := history.routine_start_tables
  have initialModes : DeclaredFormalModes ({units := sources.units} : PackageBindings.Metadata) := by
    intro item member
    cases member
  have modes : DeclaredFormalModes specification.info := specified ▸
    readSpecification_formal_modes reader (sources.prefix .packageSpecification) _ initialModes
  have declared := modes.of_declarations (congrArg (List.map formalDeclaration) routineTables.2)
    (congrArg (List.map routineDeclaration) routineTables.1)
  have accepted : PackageBindings.validMetadata ⟨1, sources.pool.take sources.used⟩ result.info = true := by
    simp only [PackageBindings.completeMetadata, Bool.and_eq_true] at complete
    exact complete.1.1.1
  have interfaces := InterfaceDomains.from_completed_declarations typed accepted
    source.formals source.routines
  have routineOuter := source_outer_metadata (base := mixedUnitCalls reader expression routines) history.completions
  have units : result.info.units = sources.units := routineOuter.1.trans history.initial_units
  have exports := metadata_exports_before_body accepted
  rw [routineOuter.2, units] at exports
  have progress := history.declarations.cursor_order.1
  exact ⟨framed, typed, tables, frame, origins, Nat.lt_of_lt_of_le entry.2.1 progress,
    declarations, clear, bounded, declared, interfaces,
    fun item member => Nat.lt_trans (exports item member) (Nat.lt_of_lt_of_le entry.2.2 progress)⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
