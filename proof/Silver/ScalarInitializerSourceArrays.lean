module

public import Silver.ScalarInitializerSourceArrayHeaders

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

inductive ArrayReading
  | integers (values : AggregateReading IntegerOperand Interval)
  | booleans (values : AggregateReading BooleanOperand Unit)

def arrayComponentsFirst (text : Source) (state : Compose.ParserState) (parts : Compose.ArrayDeclarationParts) :=
  Compose.arrayAggregatePosition text state parts parts.length

private theorem arrayComponentsFirst_bound (text : Source) (state : Compose.ParserState) (parts : Compose.ArrayDeclarationParts)
    (bound : parts.position ≤ text.length + 1) : arrayComponentsFirst text state parts ≤ text.length + 1 := by
  unfold arrayComponentsFirst Compose.arrayAggregatePosition
  split
  · dsimp only
    split
    · exact Nat.zero_le _
    · exact Compose.fixedAfter_result_bound _ _ "=>" false (by decide)
  · exact bound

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
      (arrayComponentGrammar state parts booleans) (booleanComponentCheck caller bodies flow)).map .booleans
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

theorem readArrayDeclaration_row {file arguments state before ctx s integers booleans read}
    (found : readArrayDeclaration file arguments state before ctx s integers booleans = some read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (scalars : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (allocation : StoredArrayPrefix file.prefixBytes state before) (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes state.subtypeNames)
    (layout : s.layout = localLayout) (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (io : (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) integers).Original
      (s.caller ctx before) ExpressionActual.integer)
    (bo : (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) booleans).Original
      (s.caller ctx before) ExpressionActual.boolean)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) :
    (read.row file state s).Form ctx before ∧ (read.row file state s).admit ctx before = some (read.captured file state s) := by
  let parts := Compose.arrayDeclarationParts file.prefixBytes state
  have position : parts.position ≤ file.prefixBytes.length + 1 :=
    (Compose.Expressions.model_arrayParts_valid file.prefixBytes state bound subtypes allocation.environment.1.1).position
  have flow : initializerFlow state parts.first parts.after before.cells = s.flow ctx before := by
    rw [scalars.flow_eq, Scope.flow, layout, path]; rfl
  dsimp only [readArrayDeclaration] at found
  split at found
  · obtain ⟨out, parsed, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨checked, reading, advanced⟩ := (readArrayComponents_iff position).mp parsed
    have ready : Compose.BooleanArrayDeclarationReady file.prefixBytes state arguments parts := of_decide_eq_true checked
    have source := Compose.arrayAggregate_sound position reading.positive
    have low := ready.2.2.2.2.2.1
    have high := ready.2.2.2.2.2.2.1
    have start := arrayValuesStart_extent (parts := parts) rfl bound ready.1 low high ready.2.2.2.1 allocation.environment.1.1 subtypes source
    obtain ⟨_, _, lo, hi⟩ := arrayIndexSources parts rfl (Compose.arrayParts_boolean_anonymous ready.kind) low high
    have valid := Compose.boolean_array_declaration_binding_valid rfl ready lo hi
    change AggregateValuesAt _ (booleanComponentCheck _ _ (initializerFlow state parts.first parts.after before.cells)) _ _ out at reading
    rw [flow] at reading
    exact reading.boolean_row first start.1 start.2 advanced bo earlier scalars bits allocation ready.kind valid
  · obtain ⟨out, parsed, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨checked, reading, advanced⟩ := (readArrayComponents_iff position).mp parsed
    have ready : Compose.ArrayDeclarationReady file.prefixBytes state arguments parts := of_decide_eq_true checked
    have source := Compose.arrayAggregate_sound position reading.positive
    have low := ready.2.2.2.2.2.1
    have high := ready.2.2.2.2.2.2.1
    have start := arrayValuesStart_extent (parts := parts) rfl bound ready.1 low high ready.2.2.2.1 allocation.environment.1.1 subtypes source
    have header := Compose.arrayParts_integer_header rfl ready.integer low high ready.2.2.2.1
    have valid := Compose.array_declaration_binding_valid ready header allocation.environment.1.1 subtypes
    change AggregateValuesAt _ (integerComponentCheck _ _ (initializerFlow state parts.first parts.after before.cells) parts.componentBounds) _ _ out at reading
    rw [flow] at reading
    exact reading.integer_row first start.1 start.2 advanced io earlier scalars allocation ready.integer valid

end Silver.ScalarFunctions.Initializers
