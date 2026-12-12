module

public import Silver.ProtectedComponentInitializerChecks
public import Silver.ProtectedPublicInitialValues

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackageDeclarations
open ApplicationPackageNames ApplicationPackageFrames ApplicationPackageInitializers ApplicationPackageObjectRows
open ScalarFunctions (Actual Value)
open Packages.ProtectedObjects.Initialization

/-- Project an executed value sequence through the same removal as its binding
sequence. No value is recovered from a metadata initializer. -/
def selectInitialValues {α β : Type} (keep : α → Bool) : List α → List β → List β
  | item :: rest, value :: values =>
      if keep item then value :: selectInitialValues keep rest values
      else selectInitialValues keep rest values
  | _, _ => []

theorem selectInitialValues_map {α β : Type} (keep : α → Bool) (value : α → β)
    (items : List α) :
    selectInitialValues keep items (items.map value) = (items.filter keep).map value := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp only [List.map_cons, selectInitialValues, List.filter_cons]; split <;> simp_all

private theorem hideEntries_filter {α : Type} {selected outer : α → Bool} {before after : List α}
    (checked : hideEntries selected outer before = some after) :
    after = before.filter (fun item => !selected item) := by
  induction before generalizing after with
  | nil => simpa only [hideEntries, Option.some.injEq, List.filter_nil] using checked.symm
  | cons item rest ih =>
    simp only [hideEntries] at checked
    split at checked
    · rename_i selectedItem
      split at checked
      · simpa only [List.filter_cons, selectedItem, Bool.not_true, Bool.false_eq_true, ite_false] using ih checked
      · contradiction
    · rename_i kept
      obtain ⟨tail, next, rfl⟩ := Option.map_eq_some_iff.mp checked
      have no : selected item = false := Bool.eq_false_iff.mpr kept
      simp only [List.filter_cons, no, Bool.not_false, ite_true]
      exact congrArg (List.cons item) (ih next)

theorem hideOuter_initial_tables {text frame info name}
    (accepted : (hideOuter text frame info name).position ≠ 0) :
    (hideOuter text frame info name).scalarNames =
      frame.scalarNames.filter (fun item => !scalarMatches text name item) ∧
    (hideOuter text frame info name).booleanNames =
      frame.booleanNames.filter (fun item => !booleanMatches text name item) := by
  unfold hideOuter at accepted ⊢
  split at accepted
  · exact (accepted rfl).elim
  · rename_i allowed
    simp only [allowed]
    cases scalars : hideEntries (scalarMatches text name)
      (fun item => outerDeclaration info ⟨item.first, item.after⟩) frame.scalarNames with
    | none => simp [scalars, invalidState] at accepted
    | some scalarRows =>
      cases booleans : hideEntries (booleanMatches text name)
        (fun item => outerDeclaration info ⟨item.first, item.after⟩) frame.booleanNames with
      | none => simp [scalars, booleans, invalidState] at accepted
      | some booleanRows =>
        cases subtypes : hideEntries (subtypeMatches text name)
          (fun item => outerDeclaration info ⟨item.first, item.after⟩) frame.subtypeNames.items with
        | none => simp [scalars, booleans, subtypes, invalidState] at accepted
        | some subtypeRows =>
          simp only [scalars, booleans, subtypes, Option.bind_some, pure, bind] at accepted ⊢
          split at accepted
          · rename_i checked
            simp only [ite_eq_left checked]
            exact ⟨hideEntries_filter scalars, hideEntries_filter booleans⟩
          · exact (accepted rfl).elim

def hiddenInitialValues (text : Source) (frame : ParserState) (name : NameSpan)
    (values : OrderedValues) : OrderedValues :=
  ⟨selectInitialValues (fun item => !scalarMatches text name item) frame.scalarNames values.integers,
    selectInitialValues (fun item => !booleanMatches text name item) frame.booleanNames values.booleans⟩

theorem hiddenInitialValues_matches {text frame info name} {values : OrderedValues}
    (accepted : (hideOuter text frame info name).position ≠ 0)
    (matching : values.Matches frame) :
    (hiddenInitialValues text frame name values).Matches (hideOuter text frame info name) := by
  have tables := hideOuter_initial_tables accepted
  constructor
  · change selectInitialValues _ _ values.integers = ScalarExpression.constants _
    rw [matching.1, tables.1]
    exact selectInitialValues_map _ _ _
  · change selectInitialValues _ _ values.booleans = List.map BooleanBindings.Binding.value _
    rw [matching.2, tables.2]
    exact selectInitialValues_map _ _ _

theorem hideOuter_elaborated {text frame info name}
    (accepted : (hideOuter text frame info name).position ≠ 0)
    (elaborated : ScalarExpression.ElaboratedEnvironment frame.scalarNames) :
    ScalarExpression.ElaboratedEnvironment (hideOuter text frame info name).scalarNames := by
  intro item member
  exact elaborated item ((ApplicationPackageFrames.Native.hideOuter_rows accepted).1.subset member)

theorem readComponent_base_live {reader text frame info}
    (present : (readComponent reader text frame info).frame.position ≠ 0) :
    (componentBase text frame info).position ≠ 0 := by
  intro missing
  dsimp only [readComponent] at present
  split at present
  · exact present rfl
  · dsimp only [objectTyped] at present
    change (if decide ((componentBase text frame info).position = 0) then invalidObject else _).frame.position ≠ 0 at present
    have zero : decide ((componentBase text frame info).position = 0) = true := by
      simp only [missing, decide_true]
    rw [ite_eq_left zero] at present
    exact present rfl

theorem readComponent_storage {reader text frame info}
    (present : (readComponent reader text frame info).frame.position ≠ 0) :
    Appended (componentBase text frame info) (objectName text frame)
      (readComponent reader text frame info) := by
  dsimp only [readComponent] at present ⊢
  split at present
  · exact (present rfl).elim
  · rename_i accepted
    rw [ite_eq_right accepted]
    exact objectTyped_rows reader text frame info _ _ _ _ false _ rfl present

/-- Raw value syntax and full-domain evaluation in the actual component scope. -/
inductive ComponentValueAt (text : Source) (frame : ParserState) (info : Metadata)
    (out : ObjectResult) : Actual → Prop
  | integer {expression : Integer.Expr}
      (kind : out.mark.kind = .integer)
      (source : ScalarExpression.sourceSyntaxAt text (componentBase text frame info).scalarNames []
        (objectName text frame).first (objectName text frame).after true out.initFirst ⟨out.initAfter, expression⟩)
      (discharged : Integer.discharged
        (expression.obligations (ScalarExpression.ranges (componentBase text frame info).scalarNames)) = true)
      (value : ∀ integers, Integer.Fits
        (ScalarExpression.ranges (componentBase text frame info).scalarNames) integers →
        expression.evaluate integers = out.initialBounds.lower) :
      ComponentValueAt text frame info out (.integer expression)
  | boolean {expression : Condition}
      (kind : out.mark.kind = .boolean)
      (source : BooleanElaboration.Native.ExpressionAt text (componentBase text frame info)
        .condition out.initFirst expression out.initAfter)
      (value : ∀ integers flags,
        Integer.Fits (ScalarExpression.ranges (componentBase text frame info).scalarNames) integers →
        BooleanBindings.KnownFits (componentBase text frame info).booleanNames flags →
        ∀ values input inputValid,
          expression.evaluate values input inputValid integers flags = out.booleanValue) :
      ComponentValueAt text frame info out (.boolean expression)

theorem ComponentInitialization.original_value
    (library : BooleanElaboration.Native.SourceImports.CheckedReaders)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {text frame info out} (initialized : ComponentInitialization library.condition text frame info out)
    (textValid : ValidText text) : ∃ expression, ComponentValueAt text frame info out expression := by
  cases kind : out.mark.kind with
  | integer =>
    obtain ⟨expression, source, discharged, _, value, _⟩ :=
      initialized.calls.scalar_constant_seed kind initialized.singleton
    exact ⟨.integer expression, .integer kind source discharged
      (fun integers fitting => Value.integer.inj (value integers fitting))⟩
  | boolean =>
    let base := componentBase text frame info
    have original := initialized.boolean kind
    have succeeded : (library.condition text base out.initFirst).after ≠ 0 := by
      rw [original]
      exact (initialized.calls.boolean kind).2
    have domain : BooleanElaboration.Native.SourceChecks.Domain text base out.initFirst :=
      ⟨textValid, initialized.base.typed, initialized.base.valid, initialized.calls.cursor⟩
    obtain ⟨expression, source, evaluated⟩ :=
      library.condition_source checked text base out.initFirst domain succeeded
    rw [original] at source evaluated
    refine ⟨.boolean expression, .boolean kind source ?_⟩
    intro integers flags scalarFits booleanFits values input inputValid
    exact BooleanElaboration.evaluate_sound scalarFits booleanFits values input inputValid
      expression out.booleanValue evaluated

def ComponentStore (text : Source) (frame : ParserState) (info : Metadata)
    (state : ScalarFunctions.State) : Prop :=
  Integer.Fits (ScalarExpression.ranges (componentBase text frame info).scalarNames) state.integers ∧
    BooleanBindings.KnownFits (componentBase text frame info).booleanNames state.booleans

theorem ComponentValueAt.evaluate {text frame info out expression}
    (source : ComponentValueAt text frame info out expression)
    (state : ScalarFunctions.State) (fitting : ComponentStore text frame info state) :
    expression.evaluate state = (objectConstantSeed out).value := by
  cases source with
  | integer kind _ _ value =>
    simpa only [Actual.evaluate, objectConstantSeed, kind, ConstantSeed.value] using
      congrArg Value.integer (value state.integers fitting.1)
  | boolean kind _ value =>
    simpa only [Actual.evaluate, objectConstantSeed, kind, ConstantSeed.value] using
      congrArg Value.boolean (value state.integers state.booleans fitting.1 fitting.2
        state.values state.input state.inputValid)

theorem appended_initial_values {base name out} {values : OrderedValues} (appended : Appended base name out)
    (matching : values.Matches base) :
    (values.append (objectConstantSeed out).value).Matches out.frame := by
  cases kind : out.mark.kind with
  | integer =>
    obtain ⟨_, integers, booleans⟩ := appended.integerStorage kind
    simp only [OrderedValues.Matches, objectConstantSeed, kind, ConstantSeed.value, OrderedValues.append]
    change values.integers ++ [out.initialBounds.lower] = ScalarExpression.constants out.frame.scalarNames ∧
      values.booleans = out.frame.booleanNames.map BooleanBindings.Binding.value
    rw [integers, booleans]
    exact ⟨by simpa only [ScalarExpression.constants, List.map_append, List.map_cons, List.map_nil]
      using congrArg (fun previous => previous ++ [out.initialBounds.lower]) matching.1, matching.2⟩
  | boolean =>
    obtain ⟨_, booleans, integers⟩ := appended.booleanStorage kind
    simp only [OrderedValues.Matches, objectConstantSeed, kind, ConstantSeed.value, OrderedValues.append]
    change values.integers = ScalarExpression.constants out.frame.scalarNames ∧
      values.booleans ++ [out.booleanValue] = out.frame.booleanNames.map BooleanBindings.Binding.value
    rw [integers, booleans]
    refine ⟨matching.1, ?_⟩
    simpa only [List.map_append, List.map_cons, List.map_nil]
      using congrArg (fun previous => previous ++ [out.booleanValue]) matching.2

theorem appended_elaborated {base name out} (appended : Appended base name out)
    (elaborated : ScalarExpression.ElaboratedEnvironment base.scalarNames)
    (singleton : out.initialBounds.lower = out.initialBounds.upper) :
    ScalarExpression.ElaboratedEnvironment out.frame.scalarNames := by
  cases kind : out.mark.kind with
  | integer =>
    obtain ⟨_, integers, _⟩ := appended.integerStorage kind
    rw [integers]
    exact ScalarExpression.elaborated_append elaborated singleton
  | boolean =>
    obtain ⟨_, _, integers⟩ := appended.booleanStorage kind
    rwa [integers]

theorem ComponentValueAt.ordered_step {reader text frame info out expression} {values : OrderedValues}
    (source : ComponentValueAt text frame info out expression)
    (initialized : ComponentInitialization reader text frame info out)
    (present : out.frame.position ≠ 0) (matching : values.Matches frame)
    (elaborated : ScalarExpression.ElaboratedEnvironment frame.scalarNames)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    let hidden := hiddenInitialValues text frame (objectName text frame) values
    let state := hidden.state strings input valid
    let value := expression.evaluate state
    ComponentStore text frame info state ∧ value = (objectConstantSeed out).value ∧
      (hidden.append value).Matches out.frame ∧
      ScalarExpression.ElaboratedEnvironment out.frame.scalarNames := by
  dsimp only
  have live := readComponent_base_live (initialized.read ▸ present)
  have hiddenMatch := hiddenInitialValues_matches live matching
  have hiddenElaborated := hideOuter_elaborated live elaborated
  have fitting := hiddenMatch.fitting hiddenElaborated text info strings input valid
  change ComponentStore text frame info _ at fitting
  have evaluated := source.evaluate _ fitting
  have appended := readComponent_storage (initialized.read ▸ present)
  rw [initialized.read] at appended
  refine ⟨fitting, evaluated, ?_,
    appended_elaborated appended hiddenElaborated initialized.singleton⟩
  rw [evaluated]
  exact appended_initial_values appended hiddenMatch

def memberInitialInfo (text : Source) (state : State) : Metadata :=
  let result := readMemberSignature text state.inner state.info
  {result.info with protectedRoutineCount := result.info.routines.length}

def memberInitialName (text : Source) (state : State) : NameSpan :=
  let info := memberInitialInfo text state
  (info.routineAt info.protectedRoutineCount).specName

def memberInitialValues (text : Source) (state : State) (values : OrderedValues) : OrderedValues :=
  hiddenInitialValues text state.inner (memberInitialName text state) values

private theorem member_initial_tables {reader text state following}
    (step : signatureStep (modelReaders reader) text state = .next following) :
    let base := hideOuter text state.inner (memberInitialInfo text state) (memberInitialName text state)
    base.position ≠ 0 ∧ following.inner.scalarNames = base.scalarNames ∧
      following.inner.booleanNames = base.booleanNames := by
  dsimp only [signatureStep, modelReaders] at step
  split at step
  · split at step <;> contradiction
  · split at step
    · contradiction
    · split at step
      · contradiction
      · split at step
        · contradiction
        · rename_i live
          cases step
          exact ⟨live, rfl, rfl⟩

private theorem member_finished_tables {reader text state following}
    (step : signatureStep (modelReaders reader) text state = .finished following) :
    following.inner.scalarNames = state.inner.scalarNames ∧
      following.inner.booleanNames = state.inner.booleanNames := by
  dsimp only [signatureStep, modelReaders] at step
  split at step
  · split at step
    · contradiction
    · cases step; exact ⟨rfl, rfl⟩
  · split at step <;> (try contradiction)
    split at step <;> (try contradiction)
    split at step <;> contradiction

/-- This value trace follows each original member-name hiding operation before
the component declarations begin. -/
inductive MemberInitialValues (reader : BooleanElaboration.Native.Reader) (text : Source) :
    State → OrderedValues → State → OrderedValues → Prop
  | finished {before after values}
      (step : signatureStep (modelReaders reader) text before = .finished after) :
      MemberInitialValues reader text before values after values
  | next {before following after values finalValues}
      (step : signatureStep (modelReaders reader) text before = .next following)
      (rest : MemberInitialValues reader text following (memberInitialValues text before values) after finalValues) :
      MemberInitialValues reader text before values after finalValues

theorem MemberReads.initial_values {reader text before after}
    (trace : MemberReads reader text before after) (valid : ValidText text)
    (typed : Types.StateTyped text before) (values : OrderedValues)
    (matching : values.Matches before.inner)
    (elaborated : ScalarExpression.ElaboratedEnvironment before.inner.scalarNames) :
    ∃ finalValues, MemberInitialValues reader text before values after finalValues ∧
      Types.StateTyped text after ∧ finalValues.Matches after.inner ∧
      ScalarExpression.ElaboratedEnvironment after.inner.scalarNames := by
  induction trace generalizing values with
  | finished step =>
    have nextTyped := Types.member_typed reader valid _ typed
    rw [step] at nextTyped
    have tables := member_finished_tables step
    exact ⟨values, .finished step, nextTyped,
      ⟨matching.1.trans (congrArg ScalarExpression.constants tables.1).symm,
        matching.2.trans (congrArg (List.map BooleanBindings.Binding.value) tables.2).symm⟩,
      by rwa [tables.1]⟩
  | @next before following after step rest ih =>
    have nextTyped := Types.member_typed reader valid _ typed
    rw [step] at nextTyped
    obtain ⟨live, integers, booleans⟩ := member_initial_tables step
    have projected := hiddenInitialValues_matches live matching
    have nextMatch : (memberInitialValues text before values).Matches following.inner :=
      ⟨projected.1.trans (congrArg ScalarExpression.constants integers).symm,
        projected.2.trans (congrArg (List.map BooleanBindings.Binding.value) booleans).symm⟩
    have nextElaborated : ScalarExpression.ElaboratedEnvironment following.inner.scalarNames := by
      rw [integers]
      exact hideOuter_elaborated live elaborated
    obtain ⟨finalValues, source, finalTyped, finalMatch, finalElaborated⟩ :=
      ih nextTyped (memberInitialValues text before values) nextMatch nextElaborated
    exact ⟨finalValues, .next step source, finalTyped, finalMatch, finalElaborated⟩

structure OriginalComponentInitializer (reader : BooleanElaboration.Native.Reader) (text : Source) where
  row : ComponentInitializerRow reader text
  expression : Actual
  source : ComponentValueAt text row.before.inner row.before.info row.object expression

def OriginalComponentInitializer.hidden {reader text}
    (item : OriginalComponentInitializer reader text) (values : OrderedValues) : OrderedValues :=
  hiddenInitialValues text item.row.before.inner (objectName text item.row.before.inner) values

def evaluateOriginalComponents {reader text} (strings : Bindings.Values) (input : Source) (valid : Bool) :
    OrderedValues → List (OriginalComponentInitializer reader text) → OrderedValues
  | values, [] => values
  | values, item :: rest =>
      let hidden := item.hidden values
      evaluateOriginalComponents strings input valid
        (hidden.append (item.expression.evaluate (hidden.state strings input valid))) rest

def OriginalComponentsFit {reader text} (strings : Bindings.Values) (input : Source) (valid : Bool) :
    OrderedValues → List (OriginalComponentInitializer reader text) → Prop
  | _, [] => True
  | values, item :: rest =>
      let hidden := item.hidden values
      ComponentStore text item.row.before.inner item.row.before.info (hidden.state strings input valid) ∧
        OriginalComponentsFit strings input valid
          (hidden.append (item.expression.evaluate (hidden.state strings input valid))) rest

def loadOrderedComponents {reader text} (strings : Bindings.Values) (input : Source) (valid : Bool) :
    Nat → OrderedValues → ScalarFunctions.Frame → List (OriginalComponentInitializer reader text) → ScalarFunctions.Frame
  | _, _, backing, [] => backing
  | identity, values, backing, item :: rest =>
      let hidden := item.hidden values
      let value := item.expression.evaluate (hidden.state strings input valid)
      loadOrderedComponents strings input valid (identity + 1) (hidden.append value)
        (writeCell backing ((ApplicationPackageBodies.stateDeclaration item.row.object).cell identity) value) rest

/-- Every component RHS is evaluated over its actual projected predecessor
store, in the original component loop's order. -/
theorem ComponentInitializerInventory.ordered_values
    (library : BooleanElaboration.Native.SourceImports.CheckedReaders)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {text state rows result}
    (inventory : ComponentInitializerInventory library.condition text state rows result)
    (textValid : ValidText text) (typed : Types.StateTyped text state)
    (values : OrderedValues) (matching : values.Matches state.inner)
    (elaborated : ScalarExpression.ElaboratedEnvironment state.inner.scalarNames)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    ∃ readings : List (OriginalComponentInitializer library.condition text),
      readings.map OriginalComponentInitializer.row = rows ∧
      OriginalComponentsFit strings input valid values readings := by
  induction inventory generalizing values with
  | finished => exact ⟨[], rfl, trivial⟩
  | @next row following rows result step rest ih =>
    have nextTyped := Types.component_typed library.condition textValid row.before typed
    rw [step] at nextTyped
    obtain ⟨_, _, progress, inner, _, _, _⟩ := accepted_component step
    rw [inner] at progress
    have present : row.object.frame.position ≠ 0 := by
      change row.before.inner.position < row.object.frame.position at progress
      omega
    obtain ⟨expression, source⟩ := row.initialized.original_value library checked textValid
    let item : OriginalComponentInitializer library.condition text := ⟨row, expression, source⟩
    have next := source.ordered_step row.initialized present matching elaborated strings input valid
    obtain ⟨readings, ordered, fitting⟩ := ih nextTyped
      ((item.hidden values).append (expression.evaluate ((item.hidden values).state strings input valid)))
      (by rw [inner]; exact next.2.2.1) (by rw [inner]; exact next.2.2.2)
    exact ⟨item :: readings, congrArg (List.cons row) ordered, ⟨next.1, fitting⟩⟩

/-- The raw ordered writes equal the runtime schema loader for arbitrary
backing cells and an arbitrary starting identity. -/
theorem loadOrderedComponents_eq {reader text} (strings : Bindings.Values)
    (input : Source) (valid : Bool) (readings : List (OriginalComponentInitializer reader text))
    (values : OrderedValues) (fitting : OriginalComponentsFit strings input valid values readings)
    (identity : Nat) (backing : ScalarFunctions.Frame) :
    loadOrderedComponents strings input valid identity values backing readings =
      initializeFrom backing (orderedStateSchema identity
        (readings.map (fun item => ApplicationPackageBodies.stateDeclaration item.row.object))) := by
  induction readings generalizing identity values backing with
  | nil => rfl
  | cons item rest ih =>
    have evaluated := item.source.evaluate ((item.hidden values).state strings input valid) fitting.1
    simp only [loadOrderedComponents, List.map_cons, orderedStateSchema, initializeFrom,
      PackageBindings.StateDeclaration.semantic_cell, ApplicationPackageInitializers.state_initial_value]
    rw [evaluated]
    apply ih
    simpa only [evaluated] using fitting.2

private theorem declaration_initial_tables {text frame info entry}
    (entered : start text frame info = .next entry) :
    entry.inner.scalarNames = frame.scalarNames ∧ entry.inner.booleanNames = frame.booleanNames := by
  dsimp only [start] at entered
  split at entered
  · contradiction
  · cases entered; exact ⟨rfl, rfl⟩

theorem DeclarationHistory.initial_values
    (library : BooleanElaboration.Native.SourceImports.CheckedReaders)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {text frame info result}
    (history : DeclarationHistory library.condition text frame info result)
    (textValid : ValidText text) (framed : ReaderFrame text frame) (typed : info.Typed)
    (accepted : result.exports.position ≠ 0) (values : OrderedValues)
    (matching : values.Matches frame)
    (elaborated : ScalarExpression.ElaboratedEnvironment frame.scalarNames)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    ∃ (privateValues : OrderedValues) (rows : List (ComponentInitializerRow library.condition text))
      (readings : List (OriginalComponentInitializer library.condition text)),
      MemberInitialValues library.condition text history.entry values history.privatePart privateValues ∧
      ComponentInitializerInventory library.condition text history.privatePart rows result ∧
      readings.map OriginalComponentInitializer.row = rows ∧
      rows.map ComponentInitializerRow.object = history.objects ∧
      OriginalComponentsFit strings input valid privateValues readings ∧
      ∀ backing, loadOrderedComponents strings input valid 1 privateValues backing readings =
        initializeFrom backing result.info.stateSchema := by
  have entryTyped := Types.start_typed textValid frame framed info typed
  rw [history.entered] at entryTyped
  have tables := declaration_initial_tables history.entered
  have entryMatch : values.Matches history.entry.inner :=
    ⟨matching.1.trans (congrArg ScalarExpression.constants tables.1).symm,
      matching.2.trans (congrArg (List.map BooleanBindings.Binding.value) tables.2).symm⟩
  have entryElaborated : ScalarExpression.ElaboratedEnvironment history.entry.inner.scalarNames := by
    rwa [tables.1]
  obtain ⟨privateValues, members, privateTyped, privateMatch, privateElaborated⟩ :=
    history.members.initial_values textValid entryTyped values entryMatch entryElaborated
  obtain ⟨rows, inventory, objects⟩ :=
    history.components.initializer_inventory textValid privateTyped accepted
  obtain ⟨readings, ordered, fitting⟩ :=
    inventory.ordered_values library checked textValid privateTyped privateValues privateMatch privateElaborated
      strings input valid
  refine ⟨privateValues, rows, readings, members, inventory, ordered, objects, fitting, ?_⟩
  intro backing
  rw [loadOrderedComponents_eq strings input valid readings privateValues fitting]
  have states : readings.map (fun item => ApplicationPackageBodies.stateDeclaration item.row.object) =
      result.info.states := by
    calc
      readings.map (fun item => ApplicationPackageBodies.stateDeclaration item.row.object) =
          (readings.map OriginalComponentInitializer.row).map
            (fun row => ApplicationPackageBodies.stateDeclaration row.object) := by
        simp only [List.map_map, Function.comp_def]
      _ = (rows.map ComponentInitializerRow.object).map ApplicationPackageBodies.stateDeclaration := by
        simp only [ordered, List.map_map, Function.comp_def]
      _ = result.info.states := by rw [objects, ← (history.cells accepted).1]
  rw [states, orderedStateSchema_metadata]

end Silver.Packages.ProtectedObjects.Specification
