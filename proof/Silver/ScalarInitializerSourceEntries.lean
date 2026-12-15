module

public import Silver.ScalarInitializerTextReader
public import Silver.ComposeMain

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages

/-- Read the accepted header's fallback from the same original literal as
Argument_At. Named Default associations and doubled quotes are decoded at its
actual value cursor. -/
def readArgument (text : Source) (before : Compose.ParserState) : Option (Source × Compose.ParserState) :=
  let after := Compose.argumentAt text before
  if after.position = 0 then none else some (quotedBytes text (Compose.argumentDefaultPosition text before + 1), after)

private theorem literalBytes_exact {text bytes : Source} {p value} (literal : Compose.LiteralReading text p bytes value) :
    quotedBytes text (p + 1) = bytes := by
  cases literal with | literal _ _ _ original => exact quotedBytes_exact original

theorem argumentBytes_exact {text : Source} {before after : Compose.ParserState} {fallback : Source}
    (source : Compose.ArgumentAt text before fallback after) :
    quotedBytes text (Compose.argumentDefaultPosition text before + 1) = fallback := by
  cases source with
  | argument _ _ _ _ literal => exact literalBytes_exact literal

theorem readArgument_iff {text before after fallback} :
    readArgument text before = some (fallback, after) ↔ Compose.ArgumentAt text before fallback after := by
  constructor
  · intro accepted
    dsimp only [readArgument] at accepted
    split at accepted
    · contradiction
    · rename_i present
      obtain ⟨actual, source⟩ := Compose.argument_sound text before present
      cases accepted
      simpa only [argumentBytes_exact source] using source
  · intro source
    have present : after.position ≠ 0 := by cases source <;> assumption
    simp only [readArgument, Compose.argument_complete source, present, ↓reduceIte, argumentBytes_exact source]

/-- The argument row cannot contain user-function occurrences. Its value is
selected anew from the raw arguments for this execution. -/
def argumentScope : Scope :=
  let catalog : Visibility.Catalog :=
    {role := .noUserCalls
     locals := {}
     library := {}
     subtypes := {}
     formals := []
     allowsProtectedCalls := false}
  ⟨localLayout, catalog, fun _ _ => none, []⟩

def argumentRow (file : OriginalFile) (before after : Compose.ParserState) : Declaration :=
  ⟨file.site ⟨before.position, after.position⟩, argumentScope,
    .text (before.names.length + 1) ⟨.argument, false⟩, .argument⟩

def TextCell.ofBinding (info : Bindings.BindingInfo) : TextCell :=
  ⟨if info.dynamic then .argument else .fixed (Compose.BindingInfo.objectBounds info), info.mutable⟩

theorem textNames_fresh (names : Bindings.BindingEnvironment) : TextNames.ofBindings names (names.length + 1) = none := by
  simp [TextNames.ofBindings, Bindings.BindingEnvironment.get]

theorem textNames_append (names : Bindings.BindingEnvironment) (info : Bindings.BindingInfo) :
    TextNames.ofBindings (names ++ [info]) = Bindings.put (TextNames.ofBindings names) (names.length + 1) (some (TextCell.ofBinding info)) := by
  funext i
  by_cases zero : i = 0
  · subst i; simp [TextNames.ofBindings, Bindings.BindingEnvironment.get, Bindings.put]
  · by_cases same : i = names.length + 1
    · subst i; simp [TextNames.ofBindings, Bindings.BindingEnvironment.get, Bindings.put, TextCell.ofBinding]
    · by_cases before : i - 1 < names.length
      · simp [TextNames.ofBindings, Bindings.BindingEnvironment.get, Bindings.put, zero, same, List.getElem?_append_left before]
      · have beyond : (names ++ [info]).length ≤ i - 1 := by simp only [List.length_append, List.length_singleton]; omega
        simp [TextNames.ofBindings, Bindings.BindingEnvironment.get, Bindings.put, zero, same,
          List.getElem?_eq_none (by omega : names.length ≤ i - 1), List.getElem?_eq_none beyond]

structure ArgumentSourceRow (file : OriginalFile) (ctx : EntryContext) (facts : Facts) (before after : Compose.ParserState)
    (fallback : Source) : Prop where
  source : Compose.ArgumentAt file.prefixBytes before fallback after
  firstSlot : before.names.length + 1 = 1
  form : (argumentRow file before after).Form ctx facts
  admitted : (argumentRow file before after).admit ctx facts = some ()
  projected : ((argumentRow file before after).next ctx facts ()).texts = TextNames.ofBindings after.names
  fallbackBytes : quotedBytes file.prefixBytes (Compose.argumentDefaultPosition file.prefixBytes before + 1) = fallback
  fallbackDomain : fallback.length ≤ file.prefixBytes.length ∧ Bindings.Printable fallback

theorem argument_source_row {file : OriginalFile} {before after fallback} {ctx : EntryContext} {facts : Facts}
    (arguments : ctx.hasArguments = true) (tables : facts.texts = TextNames.ofBindings before.names)
    (accepted : readArgument file.prefixBytes before = some (fallback, after)) : ArgumentSourceRow file ctx facts before after fallback := by
  have source := readArgument_iff.mp accepted
  have vacant : facts.texts (before.names.length + 1) = none := tables ▸ textNames_fresh before.names
  have ready : EarlierBodiesReady ctx.schema argumentScope.earlier := ⟨fun _ _ _ => rfl,
    fun _ _ _ found => by cases found⟩
  refine ⟨source, ?_, ⟨⟨ready, fun _ h => by cases h⟩, trivial, vacant, trivial, fun _ h => by cases h⟩,
    ?_, ?_, argumentBytes_exact source, ?_⟩
  · cases source with | argument _ _ _ empty _ => simp [empty]
  · change ((TextTerm.argument.check facts.texts (argumentScope.caller ctx facts) _ _).bind fun e =>
      if e.accepts .argument then some () else none) = some ()
    simp [TextTerm.check, Scope.caller, arguments, TextEstimate.dynamic, TextEstimate.accepts, TextDomain.lengthBound,
      Compose.LengthSummary.ofExact, Compose.LengthSummary.exact, Compose.LengthSummary.upper, Bindings.Bound.summary]
  · cases source with
    | argument _ _ _ _ _ =>
      change Bindings.put facts.texts _ _ = TextNames.ofBindings (before.names ++ [_])
      rw [tables, textNames_append]; rfl
  · cases source with | argument _ _ _ _ literal => exact Compose.literalReading_domain literal

theorem argument_row_execution {file : OriginalFile} {before after fallback} {ctx : EntryContext} {facts : Facts}
    (row : ArgumentSourceRow file ctx facts before after fallback) (schema : StateSchema)
    (arguments : Arguments.Runtime.Arguments) (stores : Stores) :
    let input := Compose.selected fallback arguments
    let args := mainInputs schema input (Arguments.Runtime.inputIsValid arguments)
    let d := argumentRow file before after
    d.read args stores = some (.canonical input) ∧
      (d.target.installStores stores (.canonical input)).texts 1 = .canonical input ∧
      (d.target.installStores stores (.canonical input)).frame = stores.frame := by
  refine ⟨rfl, ?_, rfl⟩
  change Bindings.put stores.texts (before.names.length + 1) _ 1 = _
  rw [row.firstSlot, Bindings.put_same]

/-- The actual process argument vector determines input and validity together,
including the original fallback for no arguments. On the no-library route raw
arguments are unobserved by the source's closed declarations. -/
def sourceMainInputs (schema : StateSchema) (option : Option Source) (raw : Arguments.Runtime.Arguments) : Inputs :=
  match option with
  | none => mainInputs schema [] true
  | some fallback => mainInputs schema (Compose.selected fallback raw) (Arguments.Runtime.inputIsValid raw)

theorem sourceMainInputs_fit {schema : StateSchema} (valid : schema.Valid) (globals : Integer.Analysis) (booleans : Boolean.Analysis)
    (option : Option Source) (raw : Arguments.Runtime.Arguments) :
    (sourceMainInputs schema option raw).Fits (mainContext schema globals booleans option.isSome) := by
  have globalFit := initialState_fits valid
  have rangeFit := mainRanges_fit valid globals.static
  cases option with
  | none => exact ⟨globalFit, rangeFit, ⟨false, entryContext_allows _⟩, by simp [sourceMainInputs, mainInputs, Bindings.Printable], Nat.zero_le _⟩
  | some fallback =>
    have domain := Compose.selected_domain fallback raw
    refine ⟨globalFit, rangeFit, ⟨false, ?_⟩, domain.2, domain.1⟩
    change (PathFacts.Context.initial maxSourceLength).Allows (Arguments.Runtime.inputIsValid raw) (Compose.selected fallback raw).length false
    cases eq : Arguments.Runtime.inputIsValid raw with
    | true => exact PathFacts.Context.initial_valid domain.1 _
    | false =>
      rw [show Compose.selected fallback raw = [] from Arguments.Runtime.invalid_initializer_empty raw fallback eq]
      exact PathFacts.Context.initial_invalid _ _

end Silver.ScalarFunctions.Initializers
