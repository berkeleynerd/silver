module

public import Silver.ScalarInitializerHeaderRoutineWorkers
public import Silver.ScalarInitializerSinglePhysicalWalk

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ConditionNative ConditionNative.Reached

/-- One fixed worker interpretation is used by every declaration and both
the outer and closed-routine statements of this accepted physical form. -/
structure SelectedCompilation.WorkerReads {budget text result}
    (selected : SelectedCompilation budget text result) (w : PhysicalWorkers) : Prop where
  headers : SelectedHeaderCalls w selected.main.declarations.path
  entry : let entry := start text selected.form
    BodyReaders w (.single text) (Adapter.contextOf entry) (mainCatalog entry.state {}) (bodyOf entry).facts
  statements : selected.StatementWorkers w
  declaredAt : HeaderRoutineCursors w selected.main.declarations.path
  callees : ∀ routines, HeaderRoutines selected.main.declarations.path routines → ∀ routine ∈ routines,
    RoutineWorkers w (originalMain (.single text) [] .empty {} selected.main.option {}) routine

theorem SelectedCompilation.workerReads {budget text result} (selected : SelectedCompilation budget text result)
    (physical : PhysicalLibrary) : selected.WorkerReads physical.toPhysicalWorkers := by
  obtain ⟨routines, kept⟩ := selected.main.declarations.closedCallees.1
  exact ⟨selected.physicalHeaders physical, selected.bodyEntryReaders physical, selected.statementWorkers physical,
    (DeclarationPath.routineWalk kept physical True.intro (acceptedForm selected.selection.accepted).1).1,
    fun _ rows => DeclarationPath.routineWorkers rows physical True.intro (acceptedForm selected.selection.accepted).1⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
