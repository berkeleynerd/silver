module

public import Silver.ApplicationPackageOriginalElaborationStore
public import Silver.ApplicationPackageSpecificationSeedRows

@[expose] public section

/-! Ordered initializer folds over the original scalar/Boolean source readings.
These helpers retain the complete contracts of the ordinary elaboration folds
without importing the legacy whole-program SourceMeaning assembly. -/
namespace Silver.Packages.ProtectedObjects.Initialization
open Compose Compose.Expressions Predicate Packages ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageObjectRows ApplicationPackageExportRows ApplicationPackageInitializers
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

def specificationObjectRows (rows : List SpecificationItem) : List SpecificationItem :=
  rows.filter (fun row => row.inventory.seed.isSome)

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
theorem StateObjects.ordered_values (library : BooleanElaboration.Native.SourceImports.CheckedReaders)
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


end Silver.Packages.ProtectedObjects.Initialization
