module

public import Silver.ScalarInitializerSourceArrayHeaders
public import Silver.ScalarCallValidityObservations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

instance {text state arguments parts} : Decidable (Compose.ArrayDeclarationReady text state arguments parts) := by
  unfold Compose.ArrayDeclarationReady
  infer_instance

instance {text state arguments parts} : Decidable (Compose.BooleanArrayDeclarationReady text state arguments parts) := by
  unfold Compose.BooleanArrayDeclarationReady
  infer_instance

abbrev ArrayOperandGrammar (text : Source) (α : Type) :=
  Predicate.ParseContext → PackageBindings.NameSpan → Mixed.Grammar text α

def arrayComponentGrammar (state : Compose.ParserState) (parts : Compose.ArrayDeclarationParts) (grammar : ArrayOperandGrammar text α) :=
  grammar (initializationContext state parts.first parts.after) ⟨parts.first, parts.after⟩

/-- Boolean_Initializer_Model and Boolean_Initializer pass the
declaration name in Initialization_Context and select Ordinary_Input. -/
def arrayBooleanGrammar (state : Compose.ParserState) (parts : Compose.ArrayDeclarationParts)
    (grammar : ArrayOperandGrammar text BooleanOperand) :=
  grammar (initializationContext state parts.first parts.after) ⟨0, 0⟩

inductive ArrayReading
  | integers (values : AggregateReading IntegerOperand Interval)
  | booleans (values : AggregateReading BooleanOperand Unit)

/-- Each original component and its nested actuals supply the declaration
effects consumed by the physical array loop. -/
def componentEffects (embed : α → ExpressionActual) (value : Component α) : DeclarationEffects :=
  DeclarationEffects.ofSource (embed value.term) value.parsed.value.entries

def ArrayReading.effects : ArrayReading → List DeclarationEffects
  | .integers values => values.rows.map fun row => componentEffects .integer row.1
  | .booleans values => values.rows.map fun row => componentEffects .boolean row.1

def ArrayReading.queriesValidity (read : ArrayReading) : Bool :=
  read.effects.any DeclarationEffects.queriesValidity

def DeclarationEffects.accumulate (callees : PackageBindings.RoutineSet) (effect : DeclarationEffects) :
    PackageBindings.RoutineSet := PackageBindings.unionCallees callees effect.directCallees

def arrayComponentsFirst (text : Source) (state : Compose.ParserState) (parts : Compose.ArrayDeclarationParts) :=
  Compose.arrayAggregatePosition text state parts parts.length

theorem arrayComponentsFirst_bound (text : Source) (state : Compose.ParserState) (parts : Compose.ArrayDeclarationParts)
    (bound : parts.position ≤ text.length + 1) : arrayComponentsFirst text state parts ≤ text.length + 1 := by
  unfold arrayComponentsFirst Compose.arrayAggregatePosition
  split
  · dsimp only
    split
    · exact Nat.zero_le _
    · exact Compose.fixedAfter_result_bound _ _ "=>" false (by decide)
  · exact bound

/-- A usable aggregate header places the first original component inside the
current declaration's source unit, including a singleton association. -/
theorem arrayComponentsFirst_extent {text : Source} {state : Compose.ParserState} {arguments : Bool}
    (bound : state.position ≤ text.length + 1)
    (types : ArrayBindings.ValidTypes text state.arrayNames.types)
    (subtypes : IntegerSubtypes.ValidEnvironment text state.subtypeNames)
    (ready : let p := Compose.arrayDeclarationParts text state
      Compose.ArrayDeclarationReady text state arguments p ∨ Compose.BooleanArrayDeclarationReady text state arguments p)
    (first : arrayComponentsFirst text state (Compose.arrayDeclarationParts text state) ≠ 0) :
    state.position < arrayComponentsFirst text state (Compose.arrayDeclarationParts text state) ∧
      arrayComponentsFirst text state (Compose.arrayDeclarationParts text state) ≤ text.length + 1 := by
  let parts := Compose.arrayDeclarationParts text state
  have position := (Compose.Expressions.model_arrayParts_valid _ _ bound subtypes types).position
  cases ready <;> rename_i accepted <;>
    exact arrayValuesStart_extent (parts := parts) rfl bound accepted.1 accepted.2.2.2.2.2.1
      accepted.2.2.2.2.2.2.1 accepted.2.2.2.1 types subtypes (Compose.arrayAggregate_sound position first)

def readArrayComponents (text : Source) (state : Compose.ParserState) (parts : Compose.ArrayDeclarationParts)
    (ready : Bool) (g : Mixed.Grammar text α) (check : Component α → Option β) : Option (AggregateReading α β) := do
  if ready then
    let values ← readAggregateValues g check parts.length (arrayComponentsFirst text state parts)
    if state.position < arrayFollowing text values.after then some values else none
  else none

private theorem readArrayComponents_iff {text state parts ready} {g : Mixed.Grammar text α} {check : Component α → Option β} {out}
    (bound : parts.position ≤ text.length + 1) :
    readArrayComponents text state parts ready g check = some out ↔ ready = true ∧
      AggregateValuesAt g check parts.length (arrayComponentsFirst text state parts) out ∧
        state.position < arrayFollowing text out.after := by
  have extent := arrayComponentsFirst_bound text state parts bound
  constructor
  · intro found
    unfold readArrayComponents at found
    split at found
    · rename_i accepted
      obtain ⟨parsed, checked, result⟩ := Option.bind_eq_some_iff.mp found
      split at result
      · rename_i advance
        cases result
        exact ⟨accepted, (readAggregateValues_iff extent).mp checked, advance⟩
      · contradiction
    · contradiction
  · rintro ⟨accepted, source, advance⟩
    unfold readArrayComponents
    rw [ite_eq_left accepted, (readAggregateValues_iff extent).mpr source]
    exact ite_eq_left advance

/-- The original declaration selects the component kind and gives every
operand the same incoming table, self mask, callable prefix and flow. -/
def readArrayDeclaration (file : OriginalFile) (arguments : Bool) (state : Compose.ParserState) (before : Facts) (ctx : EntryContext)
    (s : Scope) (integers : ArrayOperandGrammar file.prefixBytes IntegerOperand) (booleans : ArrayOperandGrammar file.prefixBytes BooleanOperand) :
    Option ArrayReading :=
  let parts := Compose.arrayDeclarationParts file.prefixBytes state
  let caller := s.caller ctx before
  let bodies := s.earlier (initialState ctx.schema)
  let flow := initializerFlow state parts.first parts.after before.cells
  if parts.isBoolean then
    (readArrayComponents file.prefixBytes state parts (decide (Compose.BooleanArrayDeclarationReady file.prefixBytes state arguments parts))
      (arrayBooleanGrammar state parts booleans) (booleanComponentCheck caller bodies flow)).map .booleans
  else
    (readArrayComponents file.prefixBytes state parts (decide (Compose.ArrayDeclarationReady file.prefixBytes state arguments parts))
      (arrayComponentGrammar state parts integers) (integerComponentCheck caller bodies flow parts.componentBounds)).map .integers

def ArrayReading.row (file : OriginalFile) (state : Compose.ParserState) (s : Scope) : ArrayReading → Declaration
  | .integers out => originalIntegerArray file ⟨state.position, arrayFollowing file.prefixBytes out.after⟩ s
      ((Compose.arrayDeclarationParts file.prefixBytes state).binding state) (out.rows.map Prod.fst)
  | .booleans out => originalBooleanArray file ⟨state.position, arrayFollowing file.prefixBytes out.after⟩ s
      ((Compose.arrayDeclarationParts file.prefixBytes state).binding state) (out.rows.map Prod.fst)

def ArrayReading.captured (file : OriginalFile) (state : Compose.ParserState) (s : Scope) :
    (read : ArrayReading) → (read.row file state s).target.Abstract
  | .integers out => out.rows.map Prod.snd
  | .booleans _ => ()

def ArrayReading.Source (file : OriginalFile) (arguments : Bool) (state : Compose.ParserState) (before : Facts) (ctx : EntryContext)
    (s : Scope) (integers : ArrayOperandGrammar file.prefixBytes IntegerOperand) (booleans : ArrayOperandGrammar file.prefixBytes BooleanOperand)
    (read : ArrayReading) : Prop :=
  let text := file.prefixBytes
  let parts := Compose.arrayDeclarationParts text state
  let caller := s.caller ctx before
  let bodies := s.earlier (initialState ctx.schema)
  let flow := initializerFlow state parts.first parts.after before.cells
  match read with
  | .integers out => Compose.ArrayDeclarationReady text state arguments parts ∧
      AggregateValuesAt (arrayComponentGrammar state parts integers) (integerComponentCheck caller bodies flow parts.componentBounds)
        parts.length (arrayComponentsFirst text state parts) out ∧ state.position < arrayFollowing text out.after
  | .booleans out => Compose.BooleanArrayDeclarationReady text state arguments parts ∧
      AggregateValuesAt (arrayBooleanGrammar state parts booleans) (booleanComponentCheck caller bodies flow)
        parts.length (arrayComponentsFirst text state parts) out ∧ state.position < arrayFollowing text out.after

theorem readArrayDeclaration_iff {file arguments state before ctx s integers booleans read}
    (position : (Compose.arrayDeclarationParts file.prefixBytes state).position ≤ file.prefixBytes.length + 1) :
    readArrayDeclaration file arguments state before ctx s integers booleans = some read ↔
      read.Source file arguments state before ctx s integers booleans := by
  constructor
  · intro found
    dsimp only [readArrayDeclaration] at found
    split at found
    · obtain ⟨_, checked, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨ready, source, advances⟩ := (readArrayComponents_iff position).mp checked
      exact ⟨of_decide_eq_true ready, source, advances⟩
    · obtain ⟨_, checked, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨ready, source, advances⟩ := (readArrayComponents_iff position).mp checked
      exact ⟨of_decide_eq_true ready, source, advances⟩
  · cases read with
    | integers out =>
      rintro ⟨ready, source, advances⟩
      unfold readArrayDeclaration
      rw [ite_eq_right (by simp [ready.integer])]
      exact Option.map_eq_some_iff.mpr ⟨_, (readArrayComponents_iff position).mpr ⟨decide_eq_true ready, source, advances⟩, rfl⟩
    | booleans out =>
      rintro ⟨ready, source, advances⟩
      unfold readArrayDeclaration
      rw [ite_eq_left ready.kind]
      exact Option.map_eq_some_iff.mpr ⟨_, (readArrayComponents_iff position).mpr ⟨decide_eq_true ready, source, advances⟩, rfl⟩

theorem ArrayReading.Source.cursor {file arguments state before ctx s integers booleans read}
    (source : ArrayReading.Source file arguments state before ctx s integers booleans read)
    (bound : state.position ≤ file.prefixBytes.length + 1) (types : ArrayBindings.ValidTypes file.prefixBytes state.arrayNames.types)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes state.subtypeNames) :
    let parts := Compose.arrayDeclarationParts file.prefixBytes state
    let p := arrayComponentsFirst file.prefixBytes state parts
    state.position < p ∧ p ≤ file.prefixBytes.length + 1 := by
  let parts := Compose.arrayDeclarationParts file.prefixBytes state
  have position := (Compose.Expressions.model_arrayParts_valid _ _ bound subtypes types).position
  cases read <;> obtain ⟨ready, reading, _⟩ := source <;>
    exact arrayValuesStart_extent (parts := parts) rfl bound ready.1 ready.2.2.2.2.2.1 ready.2.2.2.2.2.2.1 ready.2.2.2.1 types subtypes
      (Compose.arrayAggregate_sound position reading.positive)

theorem ArrayReading.Source.row {file arguments state before ctx s integers booleans read}
    (found : ArrayReading.Source file arguments state before ctx s integers booleans read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (scalars : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (allocation : StoredArrayPrefix file.prefixBytes state before) (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes state.subtypeNames)
    (layout : s.layout = localLayout) (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (io : (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) integers).Original
      (s.caller ctx before) ExpressionActual.integer)
    (bo : (arrayBooleanGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) booleans).Original
      (s.caller ctx before) ExpressionActual.boolean)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) :
    (read.row file state s).Form ctx before ∧ (read.row file state s).admit ctx before = some (read.captured file state s) := by
  let parts := Compose.arrayDeclarationParts file.prefixBytes state
  have start := found.cursor bound allocation.environment.1.1 subtypes
  have flow : initializerFlow state parts.first parts.after before.cells = s.flow ctx before := by
    rw [scalars.flow_eq, Scope.flow, layout, path]; rfl
  cases read with
  | booleans out =>
    obtain ⟨ready, reading, advanced⟩ := found
    have low := ready.2.2.2.2.2.1
    have high := ready.2.2.2.2.2.2.1
    obtain ⟨_, _, lo, hi⟩ := arrayIndexSources parts rfl (Compose.arrayParts_boolean_anonymous ready.kind) low high
    have valid := Compose.boolean_array_declaration_binding_valid rfl ready lo hi
    change AggregateValuesAt _ (booleanComponentCheck _ _ (initializerFlow state parts.first parts.after before.cells)) _ _ out at reading
    rw [flow] at reading
    exact reading.boolean_row first start.1 start.2 advanced bo earlier scalars bits allocation ready.kind valid
  | integers out =>
    obtain ⟨ready, reading, advanced⟩ := found
    have low := ready.2.2.2.2.2.1
    have high := ready.2.2.2.2.2.2.1
    have header := Compose.arrayParts_integer_header rfl ready.integer low high ready.2.2.2.1
    have valid := Compose.array_declaration_binding_valid ready header allocation.environment.1.1 subtypes
    change AggregateValuesAt _ (integerComponentCheck _ _ (initializerFlow state parts.first parts.after before.cells) parts.componentBounds) _ _ out at reading
    rw [flow] at reading
    exact reading.integer_row first start.1 start.2 advanced io earlier scalars allocation ready.integer valid

theorem readArrayDeclaration_row {file arguments state before ctx s integers booleans read}
    (found : readArrayDeclaration file arguments state before ctx s integers booleans = some read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (scalars : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (allocation : StoredArrayPrefix file.prefixBytes state before) (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes state.subtypeNames)
    (layout : s.layout = localLayout) (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (io : (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) integers).Original
      (s.caller ctx before) ExpressionActual.integer)
    (bo : (arrayBooleanGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) booleans).Original
      (s.caller ctx before) ExpressionActual.boolean)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) :
    (read.row file state s).Form ctx before ∧ (read.row file state s).admit ctx before = some (read.captured file state s) :=
  ((readArrayDeclaration_iff (Compose.Expressions.model_arrayParts_valid _ _ bound subtypes allocation.environment.1.1).position).mp found).row
    first bound scalars bits allocation subtypes layout path io bo earlier

end Silver.ScalarFunctions.Initializers
