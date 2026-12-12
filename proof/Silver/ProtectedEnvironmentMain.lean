module

public import Silver.ProtectedEnvironmentReached
public import Silver.ProtectedMainPackage

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ApplicationPackages ControlBlocks ExpressionFunctions
open ProtectedObjects EnvironmentTrace

/-- Main enters its selected block with its actual elaborated declarations.
The ordered calls describe the execution giving the public result, for each
argument list, including invalid inputs and executions with no output. -/
theorem FullSelectedBody.environment_order {w file info header arguments before library start after}
    (main : FullSelectedBody w file info header arguments before library start after)
    (valid : info.stateSchema.Valid) (ready : PackageNative.PrefixFacts info main.final.functions library)
    (assigned output : Bool)
    (selected : start = bodyEntry file (fromHeader file info.stateSchema .empty {} info arguments (Cursor.state header)) assigned output)
    {graph} (edges : Locking.BlockEdges graph .main main.code) (raw : Arguments.Runtime.Arguments) :
    let env : Statements.Environment := ⟨main.final.functions, main.final.procedures, library⟩
    let args := sourceMainInputs info.stateSchema main.option raw
    ∃ stores result events, main.run raw = some result ∧
      FullExecuted w file start info args before main.rows (some main.initial) env after main.code stores result ∧
      Order file (mainCatalog start.state info) env localLayout info.stateSchema graph .main
        main.code (contextOf start) (mainRuntime args stores) result events ∧
      ∀ visit ∈ events, Reached main.final.functions library info.stateSchema info.protectedRoutineCount graph .main visit := by
  subst start
  let env : Statements.Environment := ⟨main.final.functions, main.final.procedures, library⟩
  have original := main.declarations.replay raw (main.initialFit raw)
  obtain ⟨_, _, stores, initialized, fit⟩ := original.enter valid assigned output
  have callable : ProcedureCall.Callable env info.stateSchema :=
    ⟨original.ready.procedures, ready.typed, ready.localOn.footprints, ready.validProcedures⟩
  obtain ⟨out, events, ordered, _⟩ := traversal main.original.source main.original.readers
    ready.valid callable main.original.calls valid (mainLayout ..) fit main.original.binders edges
  obtain ⟨_, _, ran, executed⟩ := main.execution raw
  cases Option.some.inj (initialized.symm.trans executed.elaborated)
  cases Option.some.inj (ordered.execution.symm.trans executed.ran)
  exact ⟨_, _, events, ran, executed, ordered, ordered.reached⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
