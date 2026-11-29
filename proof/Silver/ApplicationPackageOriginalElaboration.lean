module

public import Silver.ApplicationPackageOriginalElaborationStore
public import Silver.ApplicationPackageSpecificationSeedRows
public import Silver.ApplicationPackageOriginalAssembly

@[expose] public section

/-! Sequential evaluation of the original package specification followed by
its private state declarations. Each raw RHS sees the values computed by the
preceding source prefix. Native acceptance constructs the complete fitting
trace and the equality with the runtime's imported and persistent stores. -/
namespace Silver.ApplicationPackageInitializers
open Compose Compose.Expressions Predicate Packages ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageObjectRows ApplicationPackageExportRows
open ScalarFunctions (Actual Value)

def evaluateOriginalConstants {text : Source} (strings : Bindings.Values) (input : Source) (valid : Bool) :
    OrderedValues → List (OriginalConstant text) → OrderedValues
  | values, [] => values
  | values, item :: rest =>
    evaluateOriginalConstants strings input valid
      (values.append (item.expression.evaluate (values.state strings input valid))) rest

def OriginalConstantsFit {text : Source} (strings : Bindings.Values) (input : Source) (valid : Bool) :
    OrderedValues → List (OriginalConstant text) → Prop
  | _, [] => True
  | values, item :: rest =>
    ElaborationStore text item.row.before.exports item.row.before.info (values.state strings input valid) ∧
      OriginalConstantsFit strings input valid
        (values.append (item.expression.evaluate (values.state strings input valid))) rest

def loadOrderedConstants {text : Source} (strings : Bindings.Values) (input : Source) (valid : Bool) :
    OrderedValues → SharedState → List (OriginalConstant text) → SharedState
  | _, backing, [] => backing
  | values, backing, item :: rest =>
    let value := item.expression.evaluate (values.state strings input valid)
    loadOrderedConstants strings input valid (values.append value)
      (backing.write (.local item.seed.initializer.target) value) rest

theorem evaluateOriginalConstants_extends {text : Source} (strings : Bindings.Values)
    (input : Source) (valid : Bool) (readings : List (OriginalConstant text)) (values : OrderedValues) :
    (evaluateOriginalConstants strings input valid values readings).Extends values := by
  induction readings generalizing values with
  | nil => exact OrderedValues.Extends.refl _
  | cons item rest ih => exact (ih _).trans (values.append_extends _)

/-- Unlike loadOriginalConstants, this loader evaluates in the state produced
by its preceding writes. The complete prefix-fitting trace is derived from
the original specification below; it is not an accepted-program assumption. -/
theorem loadOrderedConstants_eq {text : Source} (strings : Bindings.Values)
    (input : Source) (valid : Bool) (readings : List (OriginalConstant text))
    (values : OrderedValues) (fitting : OriginalConstantsFit strings input valid values readings)
    (backing : SharedState) :
    loadOrderedConstants strings input valid values backing readings =
      initializeLocals backing ((readings.map OriginalConstant.seed).map ConstantSeed.initializer) := by
  induction readings generalizing values backing with
  | nil => rfl
  | cons item rest ih =>
    have layout (seed : ConstantSeed) : seed.initializer.layout = constantLayout := by
      cases seed <;> rfl
    have evaluated := item.source.evaluate (values.state strings input valid) fitting.1
    change item.expression.evaluate (values.state strings input valid) = item.seed.value at evaluated
    simp only [loadOrderedConstants, List.map_cons, initializeLocals, layout, ConstantSeed.evaluate]
    rw [evaluated]
    apply ih
    simpa only [evaluated] using fitting.2

private theorem subtype_value_tables {text : Source} {before after : ParserState}
    (read : SubtypeDeclarationAt text false before after) :
    after.scalarNames = before.scalarNames ∧ after.booleanNames = before.booleanNames := by
  cases read
  exact ⟨rfl, rfl⟩

private theorem SpecificationSyntax.nonobject_matches
    {reader : BooleanElaboration.Native.Reader} {text : Source}
    {before after : SpecificationState} {inventory : SpecificationSyntax} {values : OrderedValues}
    (source : inventory.SourceAt reader text before after) (none : inventory.seed = none)
    (matching : values.Matches before.exports) : values.Matches after.exports := by
  cases inventory with
  | routine =>
    change specificationRoutine (modelSpecificationCalls reader) text before = .next after at source
    dsimp only [specificationRoutine] at source
    split at source
    · contradiction
    · obtain ⟨rfl, _⟩ := continue_specification_next source
      exact matching
  | subtype inventory =>
    have run := source.1
    dsimp only [specificationSubtype, modelSpecificationCalls] at run
    split at run
    · contradiction
    · rename_i present
      have tables := subtype_value_tables (subtype_declaration_sound text before.exports false present)
      split at run
      · contradiction
      · unfold appendExport at run
        obtain ⟨rfl, _⟩ := continue_specification_next run
        constructor
        · change values.integers = ScalarExpression.constants _
          rw [tables.1]
          exact matching.1
        · change values.booleans = List.map BooleanBindings.Binding.value _
          rw [tables.2]
          exact matching.2
  | object => cases none

private theorem SpecificationSyntax.object_frame
    {reader : BooleanElaboration.Native.Reader} {text : Source}
    {before after : SpecificationState} {out : ObjectResult} {inventory : ObjectSyntax}
    (source : (SpecificationSyntax.object out inventory).SourceAt reader text before after) :
    after.exports = out.frame := by
  have parsed := source.2.1
  have run := source.1
  have accepted := specification_object_present parsed run
  dsimp only [specificationObject, modelSpecificationCalls] at run
  simp only [parsed, accepted.1, accepted.2, decide_false, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ite_false] at run
  unfold appendExport at run
  obtain ⟨rfl, _⟩ := continue_specification_next run
  rfl

def specificationExitValues (values : OrderedValues) : SpecificationExit → Prop
  | .returned _ => True
  | .ready final => values.Matches final.exports ∧
      ScalarExpression.ElaboratedEnvironment final.exports.scalarNames

def specificationObjectRows (rows : List SpecificationItem) : List SpecificationItem :=
  rows.filter (fun row => row.inventory.seed.isSome)

/-- Every source prefix supplies the actual next elaboration store. The
returned readings are ordered, evaluate raw original syntax, and retain the
complete preappend fitting trace for every Integer/Boolean combination. -/
theorem SpecificationInventories.ordered_values {objects : ObjectLibraries}
    (library : BooleanElaboration.Native.SourceImports.Library objects)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {text : Source} (textValid : ValidText text) {before : SpecificationState}
    {rows : List SpecificationItem} {exit : SpecificationExit}
    (history : SpecificationInventories library.condition text before rows exit)
    (framed : ReaderFrame text before.exports) (values : OrderedValues)
    (matching : values.Matches before.exports)
    (elaborated : ScalarExpression.ElaboratedEnvironment before.exports.scalarNames)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    ∃ readings : List (OriginalConstant text),
      readings.map OriginalConstant.seed = specificationSeeds rows ∧
      readings.map OriginalConstant.row = specificationObjectRows rows ∧
      (∀ item ∈ readings, item.row ∈ rows) ∧
      OriginalConstantsFit strings input valid values readings ∧
      specificationExitValues (evaluateOriginalConstants strings input valid values readings) exit := by
  induction history generalizing values with
  | returned => exact ⟨[], rfl, rfl, by simp, trivial, trivial⟩
  | ready step =>
    cases specification_ready_same step
    exact ⟨[], rfl, rfl, by simp, trivial, matching, elaborated⟩
  | @next row rows exit step source rest ih =>
    have nextFrame : ReaderFrame text row.after.exports := by
      have retained := specification_step_framed library.condition textValid row.before framed
      rwa [step] at retained
    have nextElaborated := SpecificationSyntax.elaborated source elaborated
    cases selected : row.inventory with
    | routine =>
      have none : row.inventory.seed = none := by rw [selected]; rfl
      have next := SpecificationSyntax.nonobject_matches source none matching
      obtain ⟨readings, ordered, sameRows, owned, fitting, finished⟩ := ih nextFrame values next nextElaborated
      refine ⟨readings, ?_, ?_, ?_, fitting, finished⟩
      · simpa only [specificationSeeds, List.filterMap_cons, selected, SpecificationSyntax.seed] using ordered
      · simpa [specificationObjectRows, selected, SpecificationSyntax.seed] using sameRows
      · exact fun item member => List.mem_cons_of_mem _ (owned item member)
    | subtype inventory =>
      have none : row.inventory.seed = none := by rw [selected]; rfl
      have next := SpecificationSyntax.nonobject_matches source none matching
      obtain ⟨readings, ordered, sameRows, owned, fitting, finished⟩ := ih nextFrame values next nextElaborated
      refine ⟨readings, ?_, ?_, ?_, fitting, finished⟩
      · simpa only [specificationSeeds, List.filterMap_cons, selected, SpecificationSyntax.seed] using ordered
      · simpa [specificationObjectRows, selected, SpecificationSyntax.seed] using sameRows
      · exact fun item member => List.mem_cons_of_mem _ (owned item member)
    | object out inventory =>
      have reading := source
      rw [selected] at reading
      have parsed := reading.2.1
      have present := (specification_object_present parsed reading.1).1
      obtain ⟨expression, original⟩ := object_original_value library checked text textValid
        row.before.exports framed row.before.info parsed present
      let item : OriginalConstant text := ⟨row, out, inventory, expression, selected, original⟩
      have advance := original.ordered_step parsed present matching elaborated strings input valid
      have next : (values.append (expression.evaluate (values.state strings input valid))).Matches
          row.after.exports := by
        rw [SpecificationSyntax.object_frame reading]
        exact advance.2.2.1
      obtain ⟨readings, ordered, sameRows, owned, fitting, finished⟩ :=
        ih nextFrame (values.append (expression.evaluate (values.state strings input valid))) next nextElaborated
      refine ⟨item :: readings, ?_, ?_, ?_, ⟨advance.1, fitting⟩, finished⟩
      · simpa only [List.map_cons, specificationSeeds, List.filterMap_cons, selected,
          SpecificationSyntax.seed, item, OriginalConstant.seed] using
          congrArg (List.cons (objectConstantSeed out)) ordered
      · simpa [specificationObjectRows, selected, SpecificationSyntax.seed, item] using
          congrArg (List.cons row) sameRows
      · intro observed member
        rcases List.mem_cons.mp member with same | later
        · subst observed
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (owned observed later)

structure OriginalStateInitializer (text : Source) where
  row : StateObject
  expression : Actual
  source : OriginalValueAt text row.before.globals row.before.info row.object expression

def evaluateOriginalStates {text : Source} (strings : Bindings.Values) (input : Source) (valid : Bool) :
    OrderedValues → List (OriginalStateInitializer text) → OrderedValues
  | values, [] => values
  | values, item :: rest =>
    evaluateOriginalStates strings input valid
      (values.append (item.expression.evaluate (values.state strings input valid))) rest

def OriginalStatesFit {text : Source} (strings : Bindings.Values) (input : Source) (valid : Bool) :
    OrderedValues → List (OriginalStateInitializer text) → Prop
  | _, [] => True
  | values, item :: rest =>
    ElaborationStore text item.row.before.globals item.row.before.info (values.state strings input valid) ∧
      OriginalStatesFit strings input valid
        (values.append (item.expression.evaluate (values.state strings input valid))) rest

def loadOrderedStates {text : Source} (strings : Bindings.Values) (input : Source) (valid : Bool) :
    Nat → OrderedValues → ScalarFunctions.Frame → List (OriginalStateInitializer text) → ScalarFunctions.Frame
  | _, _, backing, [] => backing
  | identity, values, backing, item :: rest =>
    let value := item.expression.evaluate (values.state strings input valid)
    loadOrderedStates strings input valid (identity + 1) (values.append value)
      (writeCell backing ((stateDeclaration item.row.object).cell identity) value) rest

def orderedStateSchema : Nat → List PackageBindings.StateDeclaration → StateSchema
  | _, [] => []
  | identity, item :: rest => item.semantic identity :: orderedStateSchema (identity + 1) rest

private theorem orderedStateSchema_getElem? (declarations : List PackageBindings.StateDeclaration)
    (identity index : Nat) :
    (orderedStateSchema identity declarations)[index]? =
      (declarations[index]?).map (fun item => item.semantic (identity + index)) := by
  induction declarations generalizing identity index with
  | nil => simp [orderedStateSchema]
  | cons item rest ih =>
    cases index with
    | zero => simp [orderedStateSchema]
    | succ index =>
      simpa only [orderedStateSchema, List.getElem?_cons_succ, Nat.add_assoc,
        Nat.add_comm 1 index] using ih (identity + 1) index

theorem orderedStateSchema_metadata (info : PackageBindings.Metadata) :
    orderedStateSchema 1 info.states = info.stateSchema := by
  apply List.ext_getElem?
  intro index
  rw [orderedStateSchema_getElem?]
  simp only [PackageBindings.Metadata.stateSchema, List.getElem?_map]
  by_cases inside : index < info.states.length
  · rw [List.getElem?_range inside, List.getElem?_eq_getElem inside]
    simp only [Option.map_some, PackageBindings.Metadata.stateAt, Nat.add_one_sub_one,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some,
      Nat.add_comm 1 index]
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt inside),
      List.getElem?_eq_none (by simpa only [List.length_range] using Nat.le_of_not_gt inside)]
    rfl

theorem evaluateOriginalStates_extends {text : Source} (strings : Bindings.Values)
    (input : Source) (valid : Bool) (readings : List (OriginalStateInitializer text)) (values : OrderedValues) :
    (evaluateOriginalStates strings input valid values readings).Extends values := by
  induction readings generalizing values with
  | nil => exact OrderedValues.Extends.refl _
  | cons item rest ih => exact (ih _).trans (values.append_extends _)

theorem loadOrderedStates_eq {text : Source} (strings : Bindings.Values)
    (input : Source) (valid : Bool) (readings : List (OriginalStateInitializer text))
    (values : OrderedValues) (fitting : OriginalStatesFit strings input valid values readings)
    (identity : Nat) (backing : ScalarFunctions.Frame) :
    loadOrderedStates strings input valid identity values backing readings =
      initializeFrom backing (orderedStateSchema identity (readings.map (fun item => stateDeclaration item.row.object))) := by
  induction readings generalizing identity values backing with
  | nil => rfl
  | cons item rest ih =>
    have evaluated := item.source.evaluate (values.state strings input valid) fitting.1
    simp only [loadOrderedStates, List.map_cons, orderedStateSchema, initializeFrom,
      PackageBindings.StateDeclaration.semantic_cell, state_initial_value]
    rw [evaluated]
    apply ih
    simpa only [evaluated] using fitting.2

/-- Private declarations continue the public actual store. Their source
frames and RHSs remain the original StateObjects rows, including mixtures of
Integer and Boolean declarations and reads of preceding private cells. -/
theorem StateObjects.ordered_values {objects : ObjectLibraries}
    (library : BooleanElaboration.Native.SourceImports.Library objects)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {calls : UnitCalls} {text : Source} {before after : UnitState} {rows : List StateObject}
    (textValid : ValidText text) (framed : ReaderFrame text before.globals)
    (history : StateObjects calls text before rows after)
    (original : ∀ row ∈ rows, calls.objectAt text row.before.globals row.before.info false =
      objectStep (modelObjectCalls library.condition) text row.before.globals row.before.info false)
    (values : OrderedValues) (matching : values.Matches before.globals)
    (elaborated : ScalarExpression.ElaboratedEnvironment before.globals.scalarNames)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    ∃ readings : List (OriginalStateInitializer text),
      readings.map OriginalStateInitializer.row = rows ∧
      OriginalStatesFit strings input valid values readings ∧
      (evaluateOriginalStates strings input valid values readings).Matches after.globals ∧
      ScalarExpression.ElaboratedEnvironment after.globals.scalarNames := by
  induction history generalizing values with
  | finished => exact ⟨[], rfl, trivial, matching, elaborated⟩
  | @added row following final phase selected capacity parsed advanced writable rest ih =>
    have execution := (original row List.mem_cons_self).symm.trans parsed
    have present : row.object.frame.position ≠ 0 := by omega
    have nextFrame := execution ▸ objectStep_reader_frame library.condition textValid row.before.globals framed
      row.before.info false (execution ▸ present)
    obtain ⟨expression, source⟩ := object_original_value library checked text textValid
      row.before.globals framed row.before.info execution present
    let item : OriginalStateInitializer text := ⟨row, expression, source⟩
    have next := source.ordered_step execution present matching elaborated strings input valid
    obtain ⟨readings, ordered, fitting, matched, finished⟩ :=
      ih nextFrame (fun other member => original other (List.mem_cons_of_mem _ member))
        (values.append (expression.evaluate (values.state strings input valid))) next.2.2.1 next.2.2.2.1
    exact ⟨item :: readings, congrArg (List.cons row) ordered, ⟨next.1, fitting⟩, matched, finished⟩

theorem specification_start_values (calls : SpecificationCalls) (text : Source)
    (info : PackageBindings.Metadata) {first : SpecificationState}
    (started : specificationStart calls text info = .loop first) :
    OrderedValues.empty.Matches first.exports ∧
      ScalarExpression.ElaboratedEnvironment first.exports.scalarNames := by
  dsimp only [specificationStart] at started
  split at started
  · contradiction
  · split at started
    · contradiction
    · cases started
      exact ⟨OrderedValues.empty_matches rfl rfl, ScalarExpression.static_empty⟩

theorem startUnit_value_tables {calls : UnitCalls} {text : Source} {exports : ParserState}
    {info : PackageBindings.Metadata} {entry : UnitState}
    (entered : startUnit calls text exports info = .continued entry) :
    entry.globals.scalarNames = exports.scalarNames ∧ entry.globals.booleanNames = exports.booleanNames := by
  dsimp only [startUnit] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      exact ⟨rfl, rfl⟩

/-- The private persistent frame comes from the same ordered raw evaluations
that extend the public Integer/Boolean store. Whole-frame equality quantifies
over arbitrary backing, preserving every cell outside the original schema. -/
theorem BodyHistory.ordered_values {objects : ObjectLibraries}
    (booleans : BooleanElaboration.Native.SourceImports.Library objects)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    (library : ApplicationPackageCompletion.Library) {sources : ApplicationUnits.Bundle}
    {specification : SpecificationResult} {result : ApplicationAdmission.BodyResult}
    (history : BodyHistory booleans.condition
      (ApplicationPackageCompletion.LeafLibraries.model (library.calls booleans.condition)) sources specification result)
    (textValid : ValidText (sources.prefix .packageBody))
    (framed : ReaderFrame (sources.prefix .packageBody) specification.exports)
    (typed : specification.info.Typed) (values : OrderedValues)
    (matching : values.Matches specification.exports)
    (elaborated : ScalarExpression.ElaboratedEnvironment specification.exports.scalarNames)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    ∃ readings : List (OriginalStateInitializer (sources.prefix .packageBody)),
      readings.map OriginalStateInitializer.row = history.objects ∧
      OriginalStatesFit strings input valid values readings ∧
      (evaluateOriginalStates strings input valid values readings).Matches history.routinesStart.globals ∧
      (evaluateOriginalStates strings input valid values readings).Extends values ∧
      ∀ backing, loadOrderedStates strings input valid 1 values backing readings =
        initializeFrom backing result.info.stateSchema := by
  have entry := unit_start_domain booleans.condition _ textValid _ framed _ typed history.entered
  have tables := startUnit_value_tables history.entered
  have startMatch : values.Matches history.entry.globals := by
    constructor
    · rw [tables.1]
      exact matching.1
    · rw [tables.2]
      exact matching.2
  have startElaborated : ScalarExpression.ElaboratedEnvironment history.entry.globals.scalarNames := by
    rw [tables.1]
    exact elaborated
  obtain ⟨readings, ordered, fitting, matched, _⟩ :=
    StateObjects.ordered_values booleans checked textValid entry.frame history.declarations
      (fun _ _ => rfl) values startMatch startElaborated strings input valid
  refine ⟨readings, ordered, fitting, matched, evaluateOriginalStates_extends _ _ _ _ _, ?_⟩
  intro backing
  have declarations : readings.map (fun item => stateDeclaration item.row.object) = result.info.states := by
    rw [history.states, ← ordered, List.map_map]
    rfl
  rw [loadOrderedStates_eq strings input valid readings values fitting 1 backing,
    declarations, orderedStateSchema_metadata]

end Silver.ApplicationPackageInitializers

namespace Silver.ApplicationPackageMain
open Compose Compose.Expressions Predicate ApplicationPackageDeclarations ApplicationPackageFrames
open ApplicationPackageInitializers

private theorem argument_value_tables {text fallback : Source} {before after : ParserState}
    (read : ArgumentAt text before fallback after) :
    after.scalarNames = before.scalarNames ∧ after.booleanNames = before.booleanNames := by
  cases read
  exact ⟨rfl, rfl⟩

private theorem argument_value_input_present {text fallback : Source} {before after : ParserState}
    (read : ArgumentAt text before fallback after) : before.position ≠ 0 := by
  intro zero
  cases read with
  | @argument parts _ partsEq allowed _ _ _ =>
    have first := (newNameAllowed_span text before parts.first parts.after true allowed).1
    have missing : parts.first = 0 := by
      rw [← partsEq]
      simp only [argumentParts, argumentFirst, zero, skipAt, ite_true]
    omega

private theorem imported_value_tables {text : Source} {exports : ParserState}
    {info : PackageBindings.Metadata} {position : Nat}
    (present : (importedFrame text exports info position).position ≠ 0) :
    ScalarExpression.constants (importedFrame text exports info position).scalarNames =
        ScalarExpression.constants exports.scalarNames ∧
      (importedFrame text exports info position).booleanNames.map BooleanBindings.Binding.value =
        exports.booleanNames.map BooleanBindings.Binding.value := by
  unfold importedFrame at present ⊢
  dsimp only at present ⊢
  split at present
  · rename_i valid
    rw [ite_eq_left valid]
    simp [importedFrameRaw, ScalarExpression.constants, List.map_map, Function.comp_def]
  · exact False.elim (present rfl)

attribute [local irreducible] Names.readContext Compose.argumentAt Compose.declarationsAt
  ApplicationPackageFrames.importedFrame

/-- Main's imported scalar/Boolean seeds are precisely the completed public
elaboration, including the optional argument branch and every qualified row. -/
theorem argument_entry_values (other : Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata)
    (present : (argumentFrame (DeclarationLibraries.model other) sources exports info).position ≠ 0)
    (values : OrderedValues) (matching : values.Matches exports) :
    values.Matches (argumentFrame (DeclarationLibraries.model other) sources exports info) := by
  let text := textOf sources
  let frame := importedFrame text exports info (mainStart (DeclarationLibraries.model other) sources info)
  change (if (contextClauses (DeclarationLibraries.model other) sources info).argumentsWith then
    argumentAt text frame else frame).position ≠ 0 at present
  change values.Matches (if (contextClauses (DeclarationLibraries.model other) sources info).argumentsWith then
    argumentAt text frame else frame)
  cases argument : (contextClauses (DeclarationLibraries.model other) sources info).argumentsWith with
  | false =>
    simp only [argument, Bool.false_eq_true, ite_false] at present ⊢
    have imported := imported_value_tables present
    exact ⟨matching.1.trans imported.1.symm, matching.2.trans imported.2.symm⟩
  | true =>
    simp only [argument, ite_true] at present ⊢
    obtain ⟨fallback, read⟩ := argument_sound text frame present
    have imported := imported_value_tables (argument_value_input_present read)
    have tables := argument_value_tables read
    constructor
    · rw [tables.1]
      exact matching.1.trans imported.1.symm
    · rw [tables.2]
      exact matching.2.trans imported.2.symm

end Silver.ApplicationPackageMain

namespace Silver.ApplicationPackageOriginal
open Compose Compose.Expressions Predicate Packages ApplicationPackages
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageInitializers
open ApplicationPackageMain ApplicationAdmission

/-- All store-fitting assertions below are conclusions of native acceptance.
The public and private folds evaluate each RHS in the preceding original
prefix, and their persistent/local writes are tied to the runtime stores. -/
structure SourceMeaning.OrderedInitialization {library reader packageReaders mainLibrary mainOther mainReaders other sources}
    (source : SourceMeaning library reader packageReaders mainLibrary mainOther mainReaders other sources) : Prop where
  execution : ∀ (strings : Bindings.Values) (input : Source) (valid : Bool),
    ∃ (constants : List (OriginalConstant (sources.prefix .packageSpecification)))
      (states : List (OriginalStateInitializer (sources.prefix .packageBody))),
      constants.map OriginalConstant.seed = specificationSeeds source.package.specRows ∧
      constants.map OriginalConstant.row = specificationObjectRows source.package.specRows ∧
      OriginalConstantsFit strings input valid OrderedValues.empty constants ∧
      let publicValues := evaluateOriginalConstants strings input valid OrderedValues.empty constants
      publicValues.Matches source.parsed.specification.exports ∧
      publicValues.Matches (argumentFrame (mainLibrary.model mainOther) sources
        source.parsed.specification.exports source.parsed.body.info) ∧
      (∀ backing, loadOrderedConstants strings input valid OrderedValues.empty backing constants =
        initializeLocals backing ((specificationSeeds source.package.specRows).map ConstantSeed.initializer)) ∧
      states.map OriginalStateInitializer.row = source.parsed.history.objects ∧
      OriginalStatesFit strings input valid publicValues states ∧
      (evaluateOriginalStates strings input valid publicValues states).Matches source.parsed.history.routinesStart.globals ∧
      (evaluateOriginalStates strings input valid publicValues states).Extends publicValues ∧
      ∀ backing, loadOrderedStates strings input valid 1 publicValues backing states =
        initializeFrom backing source.parsed.body.info.stateSchema

theorem SourceMeaning.ordered_initialization {library : ApplicationPackageCompletion.Library}
    {objects : ObjectLibraries} (booleans : BooleanElaboration.Native.SourceImports.Library objects)
    {tokens : List String} (booleanSource : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {packageReaders mainLibrary mainOther mainReaders other sources}
    (source : SourceMeaning library booleans.condition packageReaders mainLibrary mainOther mainReaders other sources)
    (native : source.NativeFacts) : source.OrderedInitialization := by
  have specValid := specification_prefix_valid sources native.valid .packageSpecification
  have bodyValid := specification_prefix_valid sources native.valid .packageBody
  have specFrame := specification_start_framed booleans.condition
    (sources.prefix .packageSpecification) {units := sources.units}
  rw [source.package.started] at specFrame
  have specTyped := readSpecification_typed booleans.condition specValid {units := sources.units}
    (specification_seed_typed sources native.valid.1)
  rw [source.parsed.specified] at specTyped
  have initial := specification_start_values _ _ _ source.package.started
  have modeled := (mainLibrary.main_meaning mainOther native.valid source.parsed.specification.exports
    native.mainFrame source.parsed.body.info native.typed source.parsed.complete) ▸ native.mainAccepted
  have mainPresent := ((packageMainAt_accepted_iff _ _ _ _).mp modeled).argumentPresent
  constructor
  intro strings input valid
  obtain ⟨constants, seeds, ordered, _owned, fitting, finished⟩ :=
    source.package.specification.ordered_values booleans booleanSource specValid specFrame
      OrderedValues.empty initial.1 initial.2 strings input valid
  let publicValues := evaluateOriginalConstants strings input valid OrderedValues.empty constants
  have publicMatch : publicValues.Matches source.parsed.specification.exports := by
    simpa only [specificationExitValues, OrderedValues.Matches,
      source.package.specScalars, source.package.specBooleans] using finished.1
  have publicElaborated : ScalarExpression.ElaboratedEnvironment source.parsed.specification.exports.scalarNames := by
    rw [← source.package.specScalars]
    exact finished.2
  have entryMatch := argument_entry_values (mainLibrary.bodyCalls mainOther) sources
    source.parsed.specification.exports source.parsed.body.info mainPresent publicValues publicMatch
  obtain ⟨states, stateOrder, stateFits, stateMatch, extended, loaded⟩ :=
    ApplicationPackageInitializers.BodyHistory.ordered_values booleans booleanSource library source.parsed.history
      bodyValid native.bodyFrame specTyped.1 publicValues publicMatch publicElaborated strings input valid
  refine ⟨constants, states, seeds, ordered, fitting, publicMatch, entryMatch, ?_,
    stateOrder, stateFits, stateMatch, extended, loaded⟩
  intro backing
  rw [loadOrderedConstants_eq strings input valid constants OrderedValues.empty fitting backing, seeds]

end Silver.ApplicationPackageOriginal
