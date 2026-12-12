module

public import Silver.ProtectedComponentInitialValues
public import Silver.ProtectedCurrentReading

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackageDeclarations
open ApplicationPackageBodies ApplicationPackageInitializers ApplicationPackageObjectRows
open Packages.ProtectedObjects.Initialization

/-- The component fold is anchored in this specification's original prefix.
Its entering values are obtained from original public RHSs, followed by the
actual member-name projections, before any component RHS is evaluated. -/
inductive ComponentInitialLocation {reader text info result}
    (source : ExportSource reader text info result)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    OrderedValues → List (OriginalComponentInitializer reader text) → Prop
  | ordinary (empty : result.info.states = []) :
      ComponentInitialLocation source strings input valid OrderedValues.empty []
  | declared (witness : PrivatePrefix reader text source.first result)
      (publicReadings : List (OriginalConstant text))
      (prefixSource : PublicInitialPrefix reader text source.first publicReadings witness.before)
      (prefixFit : OriginalConstantsFit strings input valid OrderedValues.empty publicReadings)
      {values rows readings}
      (members : MemberInitialValues reader text witness.declaration.entry
        (evaluateOriginalConstants strings input valid OrderedValues.empty publicReadings)
        witness.declaration.privatePart values)
      (components : ComponentInitializerInventory reader text witness.declaration.privatePart rows
        (read reader text witness.before.exports witness.before.info))
      (ordered : readings.map OriginalComponentInitializer.row = rows)
      (objects : rows.map ComponentInitializerRow.object = witness.declaration.objects) :
      ComponentInitialLocation source strings input valid values readings

structure InitialValues {reader text info result} (source : ExportSource reader text info result)
    (strings : Bindings.Values) (input : Source) (valid : Bool) where
  constants : List (OriginalConstant text)
  seeds : constants.map OriginalConstant.seed = source.seeds
  publicRows : constants.map OriginalConstant.row = specificationObjectRows source.rows
  publicFit : OriginalConstantsFit strings input valid OrderedValues.empty constants
  publicMatch : (evaluateOriginalConstants strings input valid OrderedValues.empty constants).Matches result.exports
  publicElaborated : ScalarExpression.ElaboratedEnvironment result.exports.scalarNames
  componentEntry : OrderedValues
  components : List (OriginalComponentInitializer reader text)
  componentSource : ComponentInitialLocation source strings input valid componentEntry components
  componentFit : OriginalComponentsFit strings input valid componentEntry components
  states : components.map (fun item => stateDeclaration item.row.object) = result.info.states

theorem ExportSource.initial_values
    (library : BooleanElaboration.Native.SourceImports.CheckedReaders)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {text info result} (source : ExportSource library.condition text info result)
    (textValid : ValidText text) (typed : info.Typed)
    (owner : info.protectedObject = {}) (empty : info.states = [])
    (accepted : result.exports.position ≠ 0)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    Nonempty (InitialValues source strings input valid) := by
  obtain ⟨constants, seeds, publicRows, _, publicFit, publicMatch, publicElaborated⟩ :=
    source.ordered_values library checked textValid typed accepted strings input valid
  obtain ⟨origin⟩ := source.origin owner empty accepted
  cases origin with
  | ordinary _ noStates =>
    exact ⟨⟨constants, seeds, publicRows, publicFit, publicMatch, publicElaborated,
      OrderedValues.empty, [], .ordinary noStates, trivial, noStates.symm⟩⟩
  | declared witness =>
    have firstTyped := source.first_typed textValid typed
    have firstValues := specification_start_values _ _ _ source.entered
    obtain ⟨publicReadings, prefixSource, prefixFit, prefixMatch, prefixElaborated⟩ :=
      witness.path.ordered_values library checked textValid firstTyped OrderedValues.empty
        firstValues.1 firstValues.2 strings input valid
    have beforeTyped := witness.path.typed textValid firstTyped
    obtain ⟨componentEntry, rows, components, members, inventory, ordered, objects, fitting, _⟩ :=
      witness.declaration.initial_values library checked textValid beforeTyped.2 beforeTyped.1 witness.accepted
        (evaluateOriginalConstants strings input valid OrderedValues.empty publicReadings)
        prefixMatch prefixElaborated strings input valid
    refine ⟨⟨constants, seeds, publicRows, publicFit, publicMatch, publicElaborated,
      componentEntry, components, .declared witness publicReadings prefixSource prefixFit members inventory ordered objects,
      fitting, ?_⟩⟩
    calc
      components.map (fun item => stateDeclaration item.row.object) =
          (components.map OriginalComponentInitializer.row).map (fun row => stateDeclaration row.object) :=
        by simp only [List.map_map, Function.comp_def]
      _ = (rows.map ComponentInitializerRow.object).map stateDeclaration := by
        simp only [ordered, List.map_map, Function.comp_def]
      _ = result.info.states := by rw [objects, ← witness.cells.1]

def InitialValues.publicValues {reader text info result source strings input valid}
    (values : @InitialValues reader text info result source strings input valid) : OrderedValues :=
  evaluateOriginalConstants strings input valid OrderedValues.empty values.constants

theorem InitialValues.load_public {reader text info result source strings input valid}
    (values : @InitialValues reader text info result source strings input valid) (backing : SharedState) :
    loadOrderedConstants strings input valid OrderedValues.empty backing values.constants =
      initializeLocals backing (source.seeds.map ConstantSeed.initializer) := by
  rw [loadOrderedConstants_eq strings input valid values.constants OrderedValues.empty values.publicFit, values.seeds]

theorem InitialValues.load_components {reader text info result source strings input valid}
    (values : @InitialValues reader text info result source strings input valid) (backing : ScalarFunctions.Frame) :
    loadOrderedComponents strings input valid 1 values.componentEntry backing values.components =
      initializeFrom backing result.info.stateSchema := by
  rw [loadOrderedComponents_eq strings input valid values.components values.componentEntry values.componentFit,
    values.states, orderedStateSchema_metadata]

def InitialValues.componentChecks {reader text info result source strings input valid}
    (values : @InitialValues reader text info result source strings input valid) : List Predicate.Check :=
  (values.components.flatMap (fun item => item.row.obligations)).map Predicate.Check.path

theorem InitialValues.component_fragment {reader text info result source strings input valid}
    (values : @InitialValues reader text info result source strings input valid) :
    ∀ check ∈ values.componentChecks, check.InFragment := by
  intro check member
  obtain ⟨obligation, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨item, _, present⟩ := List.mem_flatMap.mp present
  exact List.all_eq_true.mp item.row.checked obligation present

end Silver.Packages.ProtectedObjects.Specification

namespace Silver.ApplicationAdmission.Current
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationUnits
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageInitializers ApplicationPackageExportRows
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed ScalarFunctions.ExpressionFunctions
open ScalarFunctions.ExpressionFunctions.PackageNative
open Packages.ProtectedObjects Initialization

variable {sources : Bundle}
  {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
  {reader cells base ambient calls result}
  {physical : ConditionNative.Reached.PhysicalLibrary}
  {parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result}

attribute [local irreducible] BodyFrame.readBodyWith

theorem ParsedPackage.suffix_initial_tables
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result) :
    parsed.history.before.globals.scalarNames = parsed.specification.exports.scalarNames ∧
      parsed.history.before.globals.booleanNames = parsed.specification.exports.booleanNames := by
  have initial := startUnit_value_tables parsed.action_outer_started
  have route := parsed.source_route
  dsimp only at route
  rcases route with ⟨_, ordinary⟩ | ⟨_, body, protectedBody⟩
  · rw [ordinary]
    exact initial
  · rw [protectedBody]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, restored⟩ := body.source
    rw [restored]
    exact initial

theorem orderedStateSchema_append (identity : Nat) (left right : List PackageBindings.StateDeclaration) :
    orderedStateSchema identity (left ++ right) = orderedStateSchema identity left ++
      orderedStateSchema (identity + left.length) right := by
  induction left generalizing identity with
  | nil => simp [orderedStateSchema]
  | cons item rest ih =>
    simp [orderedStateSchema, ih, Nat.add_comm, Nat.add_left_comm]

theorem initializeFrom_append (backing : Frame) (left right : StateSchema) :
    initializeFrom backing (left ++ right) = initializeFrom (initializeFrom backing left) right := by
  induction left generalizing backing with
  | nil => rfl
  | cons item rest ih => simp only [List.cons_append, initializeFrom, ih]

structure PackageInventory.InitialValues (inventory : PackageInventory physical parsed)
    (strings : Bindings.Values) (input : Source) (valid : Bool) where
  specificationValues : Specification.InitialValues inventory.specified strings input valid
  states : List (OriginalStateInitializer (sources.prefix .packageBody))
  stateRows : states.map OriginalStateInitializer.row = parsed.sourceSuffix.objects
  stateFit : OriginalStatesFit strings input valid specificationValues.publicValues states
  stateMatch : (evaluateOriginalStates strings input valid specificationValues.publicValues states).Matches
    parsed.sourceSuffix.routinesStart.globals
  offset : parsed.specification.info.protectedStateCount = parsed.specification.info.states.length
  loaded : ∀ backing,
    loadOrderedStates strings input valid (parsed.specification.info.protectedStateCount + 1)
      specificationValues.publicValues
      (Specification.loadOrderedComponents strings input valid 1 specificationValues.componentEntry
        backing specificationValues.components) states =
      initializeFrom backing parsed.body.info.stateSchema

theorem PackageInventory.initial_values
    (library : BooleanElaboration.Native.SourceImports.CheckedReaders)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {parsed : ParsedPackage library.condition (.packed sources .packageBody) length cells base ambient calls sources result}
    (inventory : PackageInventory physical parsed) (validSources : sources.Valid)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    Nonempty (inventory.InitialValues strings input valid) := by
  have specValid := specification_prefix_valid sources validSources .packageSpecification
  have bodyValid := specification_prefix_valid sources validSources .packageBody
  have specTyped := specification_seed_typed sources validSources.1
  obtain ⟨values⟩ := inventory.specified.initial_values library checked specValid specTyped rfl rfl
    parsed.specificationAccepted strings input valid
  have tables := parsed.suffix_initial_tables
  have matching : values.publicValues.Matches parsed.history.before.globals :=
    ⟨values.publicMatch.1.trans (congrArg ScalarExpression.constants tables.1).symm,
      values.publicMatch.2.trans (congrArg (List.map BooleanBindings.Binding.value) tables.2).symm⟩
  have elaborated : ScalarExpression.ElaboratedEnvironment parsed.history.before.globals.scalarNames := by
    rw [tables.1]
    exact values.publicElaborated
  obtain ⟨states, stateRows, stateFit, stateMatch, _⟩ :=
    StateObjects.ordered_values library checked bodyValid (parsed.suffix_entry_sources validSources).1.reader
      parsed.sourceSuffix.declarations (fun _ _ => rfl) values.publicValues matching elaborated strings input valid
  have offset : parsed.specification.info.protectedStateCount = parsed.specification.info.states.length := by
    obtain ⟨origin⟩ := inventory.specified.origin rfl rfl parsed.specificationAccepted
    cases origin with
    | ordinary owner empty =>
      have original := parsed.ordinary_specification owner
      have accepted : (readSpecification library.condition (sources.prefix .packageSpecification)
          {units := sources.units}).exports.position ≠ 0 := by
        rw [original]
        exact parsed.specificationAccepted
      have rows := (specification_rows library.condition (sources.prefix .packageSpecification)
        {units := sources.units} accepted).1
      rw [original] at rows
      rw [empty]
      exact rows.protectedStates
    | declared witness => exact witness.count
  refine ⟨⟨values, states, stateRows, stateFit, stateMatch, offset, ?_⟩⟩
  intro backing
  rw [loadOrderedStates_eq strings input valid states values.publicValues stateFit,
    values.load_components]
  have declarations : states.map (fun item => stateDeclaration item.row.object) =
      parsed.sourceSuffix.objects.map (fun row => stateDeclaration row.object) := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (fun row => stateDeclaration row.object)) stateRows
  have finalStates : parsed.body.info.states = parsed.specification.info.states ++
      parsed.sourceSuffix.objects.map (fun row => stateDeclaration row.object) := by
    rw [parsed.sourceSuffix.states, parsed.history.statePrefix]
    rfl
  rw [declarations, offset, ← orderedStateSchema_metadata, ← orderedStateSchema_metadata,
    finalStates, orderedStateSchema_append, initializeFrom_append]
  simp only [Nat.add_comm 1]

/-- The program-facing witness consumes the exact inventory already selected
by Main; it never selects another specification or callable library. -/
theorem MainReading.initial_values
    (library : BooleanElaboration.Native.SourceImports.CheckedReaders)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {parsed : ParsedPackage library.condition (.packed sources .packageBody) length cells base ambient calls sources result}
    {other : ApplicationPackageMain.Calls} {mainAmbient : ApplicationNative.Locals}
    (reading : MainReading physical parsed other mainAmbient) (validSources : sources.Valid)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    Nonempty (reading.inventory.InitialValues strings input valid) :=
  reading.inventory.initial_values library checked validSources strings input valid

/-- The initialized frame used by the program is the result of these ordered
raw initializer evaluations, with the runtime's ordinary empty backing frame. -/
theorem PackageInventory.InitialValues.initial_state
    {inventory : PackageInventory physical parsed} {strings input valid}
    (values : inventory.InitialValues strings input valid) :
    loadOrderedStates strings input valid (parsed.specification.info.protectedStateCount + 1)
      values.specificationValues.publicValues
      (Specification.loadOrderedComponents strings input valid 1 values.specificationValues.componentEntry
        ⟨Integer.emptyStore, Boolean.emptyStore⟩ values.specificationValues.components) values.states =
      initialState parsed.body.info.stateSchema := values.loaded _

/-- Adding the missing component checks preserves the exact Main/package
inventory already selected by the accepted Current program. -/
theorem MainReading.initializer_checks
    {other : ApplicationPackageMain.Calls} {mainAmbient : ApplicationNative.Locals}
    (reading : MainReading physical parsed other mainAmbient) {strings input valid}
    (values : reading.inventory.InitialValues strings input valid) :
    ∀ check ∈ values.specificationValues.componentChecks ++ reading.checks, check.InFragment := by
  intro check member
  exact (List.mem_append.mp member).elim
    (values.specificationValues.component_fragment check) (reading.fragment check)

theorem MainReading.initializer_discharge
    {other : ApplicationPackageMain.Calls} {mainAmbient : ApplicationNative.Locals}
    (reading : MainReading physical parsed other mainAmbient) {strings input valid}
    (values : reading.inventory.InitialValues strings input valid) :
    let checks := values.specificationValues.componentChecks ++ reading.checks
    Semantics.discharge (checks.map Predicate.Check.toObligation) = true ∧
      ∃ steps, steps ≤ checks.length + 1 ∧
        Semantics.DischargeSteps (checks.map Predicate.Check.toObligation) true steps := by
  dsimp only
  have finished : Semantics.discharge
      ((values.specificationValues.componentChecks ++ reading.checks).map Predicate.Check.toObligation) = true := by
    apply (Semantics.discharge_iff _).mpr
    intro obligation member
    obtain ⟨check, found, rfl⟩ := List.mem_map.mp member
    exact Predicate.Check.fragment_discharge (reading.initializer_checks values check found)
  obtain ⟨steps, bound, ran⟩ := Semantics.discharge_terminates
    ((values.specificationValues.componentChecks ++ reading.checks).map Predicate.Check.toObligation)
  rw [finished] at ran
  exact ⟨finished, steps, by simpa only [List.length_map] using bound, ran⟩

end Silver.ApplicationAdmission.Current
