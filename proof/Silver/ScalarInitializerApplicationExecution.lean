module

public import Silver.ScalarInitializerApplicationProgram
public import Silver.ApplicationPackageOriginalElaboration
public import Silver.ScalarInitializerStaticBooleanReaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions
open ApplicationAdmission ApplicationPackages ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageInitializers ApplicationPackageObjectRows ApplicationPackageExportRows
open ApplicationPackageMain ApplicationPackageFrames

/-- Rows and obligations refer to the original specification and private
declarations. Their ordered evaluations construct the exact public and
private stores used by every Main invocation. -/
structure Initialization {imports reader sources represented ambient answer}
    (program : Program imports reader sources represented ambient answer) where
  first : SpecificationState
  last : SpecificationState
  specRows : List SpecificationItem
  specStart : specificationStart (modelSpecificationCalls reader) (sources.prefix .packageSpecification)
    {units := sources.units} = .loop first
  specSource : SpecificationInventories reader (sources.prefix .packageSpecification) first specRows (.ready last)
  specChecks : discharged (specificationObligations (sources.prefix .packageSpecification) specRows) = true
  stateRows : List (StateObject × ObjectSyntax)
  stateOrder : stateRows.map Prod.fst = program.history.objects
  stateSource : ∀ entry ∈ stateRows, entry.2.SourceAt (sources.prefix .packageBody)
    entry.1.before.globals entry.1.before.info false entry.1.object
  stateChecks : discharged (stateRows.flatMap (stateObjectObligations (sources.prefix .packageBody))) = true
  evaluated : ∀ (strings : Bindings.Values) (input : Source) (valid : Bool),
    ∃ (constants : List (OriginalConstant (sources.prefix .packageSpecification)))
      (states : List (OriginalStateInitializer (sources.prefix .packageBody))),
      constants.map OriginalConstant.seed = specificationSeeds specRows ∧
      constants.map OriginalConstant.row = specificationObjectRows specRows ∧
      OriginalConstantsFit strings input valid OrderedValues.empty constants ∧
      let values := evaluateOriginalConstants strings input valid OrderedValues.empty constants
      publicValues program.specification.exports = ⟨Integer.Constants.store values.integers, values.booleanStore⟩ ∧
      (∀ backing, loadOrderedConstants strings input valid OrderedValues.empty backing constants =
        initializeLocals backing ((specificationSeeds specRows).map ConstantSeed.initializer)) ∧
      states.map OriginalStateInitializer.row = program.history.objects ∧
      OriginalStatesFit strings input valid values states ∧
      (evaluateOriginalStates strings input valid values states).Matches program.history.routinesStart.globals ∧
      (∀ backing, loadOrderedStates strings input valid 1 values backing states =
        initializeFrom backing program.packageResult.info.stateSchema) ∧
      ∀ option raw, (sourceMainInputs program.packageResult.info.stateSchema option raw).globals =
        loadOrderedStates strings input valid 1 values emptyFrame states

theorem Program.initialization (booleans : BooleanElaboration.Native.SourceImports.Current.Library)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {imports sources represented ambient answer}
    (program : Program imports booleans.condition sources represented ambient answer) : Nonempty (Initialization program) := by
  let spec := program.specification
  let history := program.history
  have specValid := specification_prefix_valid sources program.valid .packageSpecification
  have bodyValid := specification_prefix_valid sources program.valid .packageBody
  obtain ⟨first, last, rows, start, frame, _, _, _, inventory, scalars, bits, specChecks⟩ :=
    history.specification_inventory program.valid program.specified program.specAccepted
  have domain := history.original_domains program.valid program.specified program.bodyGuard
  have entry := history.entry_domain bodyValid domain.2.1 domain.1
  obtain ⟨privateRows, order, source, obligations⟩ := (state_objects_inventory (reader := booleans.condition)
    bodyValid entry.1 history.declarations (fun _ _ => rfl)).2
  refine ⟨⟨first, last, rows, start, inventory, specChecks, privateRows, order, source, obligations, ?_⟩⟩
  intro strings input valid
  have initial := specification_start_values _ _ _ start
  obtain ⟨constants, seeds, publicOrder, _, constantFit, finished⟩ := inventory.ordered_values booleans.checkedReaders checked specValid frame
    OrderedValues.empty initial.1 initial.2 strings input valid
  let values := evaluateOriginalConstants strings input valid OrderedValues.empty constants
  have publicMatch : values.Matches spec.exports := by
    simpa only [specificationExitValues, OrderedValues.Matches, scalars, bits] using finished.1
  have elaborated : ScalarExpression.ElaboratedEnvironment spec.exports.scalarNames := by
    change ScalarExpression.ElaboratedEnvironment program.specification.exports.scalarNames
    rw [← scalars]
    exact finished.2
  have tables := startUnit_value_tables history.entered
  have entryMatch : values.Matches history.entry.globals :=
    ⟨publicMatch.1.trans (congrArg ScalarExpression.constants tables.1.symm),
      publicMatch.2.trans (congrArg (List.map BooleanBindings.Binding.value) tables.2.symm)⟩
  have entryElaborated : ScalarExpression.ElaboratedEnvironment history.entry.globals.scalarNames := tables.1.symm ▸ elaborated
  obtain ⟨states, stateOrder, stateFit, finalMatch, _⟩ :=
    ApplicationPackageInitializers.StateObjects.ordered_values booleans.checkedReaders checked bodyValid
      entry.1 history.declarations (fun _ _ => rfl) values entryMatch entryElaborated strings input valid
  have stateTable := history.declarations.table
  rw [history.initial.empty, List.nil_append] at stateTable
  have finalTable := (PackageNative.source_history (base := imports.unit booleans.condition (.packed sources .packageBody)
    (bodyLength represented)) history.completions).1.states
  have loaded (backing : Frame) : loadOrderedStates strings input valid 1 values backing states =
      initializeFrom backing program.packageResult.info.stateSchema := by
    have declarations : states.map (fun i => stateDeclaration i.row.object) = program.packageResult.info.states := by
      rw [finalTable, stateTable, ← stateOrder, List.map_map]
      rfl
    rw [loadOrderedStates_eq strings input valid states values stateFit 1 backing, declarations, orderedStateSchema_metadata]
  refine ⟨constants, states, seeds, publicOrder, constantFit, ?_, ?_, stateOrder, stateFit, finalMatch, loaded, ?_⟩
  · change publicValues spec.exports = ⟨Integer.Constants.store values.integers, values.booleanStore⟩
    rw [publicMatch.1, publicMatch.booleanStore]
    rfl
  · intro backing
    rw [loadOrderedConstants_eq strings input valid constants OrderedValues.empty constantFit backing, seeds]
  · intro option raw
    cases option <;> exact (loaded emptyFrame).symm

/-- The same original package elaboration and constructed routine library
serve all runtime argument lists, including invalid arguments. -/
theorem accepted_execution (booleans : BooleanElaboration.Native.SourceImports.Current.Library)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens) (imports : Imports)
    (ambient : ApplicationNative.Locals) (represented : (ambient .bundle "sources").Representable) :
    let sources := ambient .bundle "sources"
    let calls := imports.wrapper booleans.condition sources represented ambient
    let answer := ApplicationAdmission.Native.analyzeBody.eval (ApplicationAdmission.Native.modelCallees calls) ambient
    answer.accepted = true → ∃ program : Program imports booleans.condition sources represented ambient answer,
      Nonempty (Initialization program) := by
  dsimp only
  intro accepted
  obtain ⟨program⟩ := accepted_program imports booleans.condition ambient represented accepted
  exact ⟨program, program.initialization booleans checked⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
