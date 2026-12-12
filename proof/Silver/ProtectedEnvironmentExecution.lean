module

public import Silver.ProtectedEnvironmentDispatch
public import Silver.ProtectedEnvironmentMain

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading.ActionTable
open Compose Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions ExpressionFunctions.PackageNative
open MainWalk ApplicationPackages ApplicationPackageBodies ApplicationPackageDeclarations
open ProtectedObjects EnvironmentTrace ProtectedObjects.Initialization

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {reading : Reading ctx sources}

/-- Fold the actual source inventory, with no independently chosen dispatch
tables. Even never-reached procedures must extend the induction invariant. -/
private theorem extend_all {table : reading.ActionTable} {p lib rows last final checks}
    (history : OrdinaryRuntime.Inventory ctx.physical.toPhysicalWorkers reading.fileOf reading.completionOf
      reading.declarationOf (sources.prefix .packageSpecification) reading.program.specification
      reading.original.inventory.specified.seeds p lib rows last final checks)
    (prior : reading.PriorTo p lib rows) (procedures : table.Procedures lib)
    (functions : last.routines <+: reading.original.inventory.functions.routines)
    (later : KeepsActions final reading.original.inventory.library) (edges : reading.WrapperEdges) :
    table.Procedures final := by
  induction history with
  | nil => exact procedures
  | cons source rest ih =>
    have allRows := OrdinaryRuntime.Inventory.cons source rest
    have next : table.Procedures _ := procedures.step prior source.toLibraryRow (allRows.keeps_functions.trans functions)
      (rest.keepsActions.trans later) edges
    intro caller id before args world observed entry
    exact @ih (prior.advance source.toLibraryRow) next functions later caller id before args world observed entry

theorem procedures (table : reading.ActionTable) (edges : reading.WrapperEdges) :
    table.Procedures reading.original.inventory.library :=
  extend_all reading.original.inventory.routineSource ⟨[], rfl, .nil _ _⟩ table.initial
    (List.prefix_refl _) (.refl _) edges

/-- This is the precise Main runtime used in the observable behavior of the
accepted reading. The initialized store is the source elaboration, and the
full call tree, including its ordered acquisitions, returns this same result. -/
def EnvironmentRun (table : reading.ActionTable) (raw : Arguments.Runtime.Arguments)
    (actions : List Acquisition) : Prop :=
  let main := reading.original.main
  let info := reading.program.body.info
  let args := sourceMainInputs info.stateSchema main.option raw
  let file := OriginalFile.packed sources .mainBody
  let start := packageBody sources
    (packageDeclarations (bodyHelpers ctx.imports.main) sources reading.program.specification.exports info)
  let env : Statements.Environment := ⟨main.final.functions, main.final.procedures, reading.original.inventory.library⟩
  let result := reading.original.runtime raw
  ∃ stores visits,
    executeDeclarations args (freshStores (publicValues reading.program.specification.exports)) main.rows = some stores ∧
    (∀ strings,
      let values := reading.initialization strings args.input args.valid
      (mainRuntime args stores).shared.globals =
        loadOrderedStates strings args.input args.valid (reading.program.specification.info.protectedStateCount + 1)
          values.specificationValues.publicValues
          (Specification.loadOrderedComponents strings args.input args.valid 1 values.specificationValues.componentEntry
            ⟨Integer.emptyStore, Boolean.emptyStore⟩ values.specificationValues.components) values.states) ∧
    Order file (mainCatalog start.state info) env localLayout info.stateSchema reading.metadata .main
      main.code (contextOf start) (mainRuntime args stores) result visits ∧
    table.Expansion .main visits actions

attribute [local irreducible] fromHeader packageArguments MainPhysical.packageHeader fullMainScan
  metadata Context.answer ApplicationAdmission.Current.MainReading.runtime

private theorem globals (schema : StateSchema) (option : Option Source) (raw : Arguments.Runtime.Arguments) :
    (sourceMainInputs schema option raw).globals = initialState schema := by
  cases option <;> rfl

set_option maxHeartbeats 375000 in
theorem environment_run (table : reading.ActionTable)
    (edges : reading.WrapperEdges) (direct : Locking.BlockEdges reading.metadata .main reading.original.main.code)
    (raw : Arguments.Runtime.Arguments) :
    ∃ actions, table.EnvironmentRun raw actions ∧
      ∀ a ∈ actions, ∃ visit, table.Acquired a.caller visit a ∧
        Locking.ActivePriority 48 97 reading.metadata a.caller 48 ∧
        Locking.ActivePriority 48 97 reading.metadata (.routine a.request.identity) 97 ∧
        ∀ next, ¬Locking.Direct reading.metadata (.routine a.request.identity) next := by
  let info := reading.program.body.info
  let main := reading.original.main
  let helpers := bodyHelpers ctx.imports.main
  let read := packageDeclarations helpers sources reading.program.specification.exports info
  obtain ⟨stores, result, visits, ran, executed, ordered, reached⟩ :=
    main.environment_order reading.schema_valid reading.original.ready read.control.assignedInFunctions false
      rfl direct raw
  have actual := Option.some.inj (ran.symm.trans (reading.original.ran raw))
  rw [actual] at ordered
  have scope := reading.metadata_source.2.2.2.1
  rw [← scope] at reached
  obtain ⟨actions, tree⟩ := Procedures.expand (table := table) (table.procedures edges)
    reading.original.ready (List.prefix_refl _) reached
  refine ⟨actions, ⟨stores, visits, executed.elaborated, ?_, ordered, tree⟩, tree.safe .environment⟩
  intro strings
  dsimp only
  let args := sourceMainInputs info.stateSchema main.option raw
  exact (globals info.stateSchema main.option raw).trans
    (reading.initialization strings args.input args.valid).initial_state.symm

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading.ActionTable
