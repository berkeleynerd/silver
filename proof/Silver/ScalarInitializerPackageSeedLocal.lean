module

public import Silver.ScalarInitializerPackageLocalExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageSeed
open Occurrence Compose Compose.Expressions Packages PackageStored PackagePhysical
open ApplicationPackageObjectRows ApplicationPackageInitializers ApplicationPackageRoutineClosedFrames
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageFormalStorage

/-- The original specification and Routine_Frame establish the complete
local-walk invariant, including hidden constants and the fresh source suffix. -/
theorem local_state {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specStart specEnd : SpecificationState} {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    {calls : ApplicationPackageRoutineFrame.Calls}
    (body : calls.bodyEnvironment = ScalarExpression.bodyEnvironment)
    (hide : calls.hideOuter = ApplicationPackageFrames.hideOuter)
    (append : calls.appendFormal = appendFormal)
    {text : Source} {globals entered : ParserState} {info : PackageBindings.Metadata} {routine position bound : Nat}
    (prior : StateFrame info.states globals) (tables : Tables globals)
    (origin : GlobalScalarOrigins specEnd.exports.scalarNames info.states globals.scalarNames)
    (window : HeaderWindow globals.position position ((formalIndices (info.routineAt routine)).map info.parameterAt))
    (separate : specText.length < globals.position) (extent : position ≤ bound + 1)
    (parsed : ApplicationPackageRoutineFrame.routineFrame calls text globals info routine position = entered)
    (present : entered.position ≠ 0) (typed : ApplicationPackageFrames.StateType entered) :
    let ctx := context info specText.length specEnd.exports entered
    let initial := facts info specText.length specEnd.exports entered
      (routineInputs info (info.routineAt routine)) (specificationSeeds specRows)
    LocalState bound info ctx entered initial ∧
      ∀ i, 0 < i → i ≤ info.states.length → (info.stateAt i).name.first < entered.position := by
  obtain ⟨stored, frontier, ordered, stateRows⟩ := source specified specOrder specEmpty body hide append
    prior tables origin window separate extent parsed present
  have closed : Closed entered := parsed ▸ routineFrame_closed hide append tables (parsed ▸ present)
  refine ⟨⟨stored, closed.toTables, typed.scalarCount, ?_, frontier⟩, stateRows⟩
  exact ⟨fun row member => ordered.1.before _ (List.mem_map_of_mem member),
    fun row member => ordered.2.before _ (List.mem_map_of_mem member)⟩

end Silver.ScalarFunctions.Initializers.PackageSeed
