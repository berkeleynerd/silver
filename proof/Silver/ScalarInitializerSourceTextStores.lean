module

public import Silver.ScalarInitializerSourceTextDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

attribute [local irreducible] textGrammar Compose.characterDeclarationParts

structure StoredTextPrefix (state : Compose.ParserState) (before : Facts) : Prop where
  names : before.texts = TextNames.ofBindings state.names
  count : state.names.length ≤ Compose.maxBindings
  metadata : Compose.NamesBoundsValid state.names

private theorem characterGuards {text state arguments} {parts : Compose.CharacterDeclarationParts}
    (checked : Compose.characterDeclarationRejected text state arguments parts = false) :
    Compose.newNameAllowed text state parts.first parts.after arguments = true ∧ state.names.length ≠ Compose.maxBindings := by
  constructor
  · cases allowed : Compose.newNameAllowed text state parts.first parts.after arguments with
    | true => rfl
    | false => simp [Compose.characterDeclarationRejected, allowed] at checked
  · intro full; simp [Compose.characterDeclarationRejected, full] at checked

theorem TextObjectSourceAt.header {file arguments state before ctx s kind integers read}
    (source : TextObjectSourceAt file arguments state before ctx s kind integers read) :
    Compose.newNameAllowed file.prefixBytes state (Compose.declarationFirst file.prefixBytes state)
      (Compose.declarationAfter file.prefixBytes state) arguments = true ∧
    state.names.length ≠ Compose.maxBindings ∧ read.following ≠ 0 := by
  cases kind with
  | string => exact ⟨source.accepted.1, source.accepted.2.2.1, source.accepted.2.1⟩
  | character =>
    have guards := characterGuards source.accepted.1
    exact ⟨by simpa only [Compose.characterDeclarationParts] using guards.1, guards.2,
      Nat.ne_of_gt (Nat.zero_lt_of_lt source.accepted.2)⟩

theorem TextObjectSourceAt.row {file arguments state before ctx s kind integers read}
    (source : TextObjectSourceAt file arguments state before ctx s kind integers read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (scalars : StoredScalarPrefix state before) (texts : StoredTextPrefix state before)
    (layout : s.layout = localLayout) (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (original : (textObjectIntegers state integers).Original (s.caller ctx before) ExpressionActual.integer)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) :
    file.Contains ⟨state.position, read.following⟩ ∧ (read.row file state s kind).Form ctx before ∧
      (read.row file state s kind).admit ctx before = some () := by
  let text := file.prefixBytes
  let raw := read.value.value.term
  let caller := s.caller ctx before
  let scope := s.withEntries (componentEntries raw.components)
  let checker := scope.checker ctx caller
  let flow := initializerFlow state (Compose.declarationFirst text state) (Compose.declarationAfter text state) before.cells
  let info := read.binding text state kind
  have startBound := kind.valueFirst_bound text state
  have parsed := (textGrammar_original startBound source.parsed).source
  have name := (Compose.newNameAllowed_span _ _ _ _ _ source.header.1).2
  have start := kind.valueFirst_after bound name parsed.start
  have extent := (parsed.parts startBound).extent
  have semicolon := source.semicolon
  have last : read.value.after < read.following := semicolon ▸ Compose.Expressions.model_fixed_advances _ _ ";" false extent.2
    (by decide) (semicolon ▸ source.header.2.2)
  have span : file.Contains ⟨state.position, read.following⟩ :=
    ⟨first, Nat.lt_trans start (Nat.lt_trans extent.1 last), semicolon ▸ Compose.fixedAfter_result_bound _ _ ";" false (by decide)⟩
  have fresh := texts.names ▸ textNames_fresh state.names
  have form := parsed.original_form span start startBound (Nat.le_of_lt last) s original earlier _ (TextCell.ofBinding info) fresh
  have checked : raw.term.check (TextNames.ofBindings state.names) caller checker flow = some read.estimate := source.checked
  have accepts : read.estimate.accepts (TextCell.ofBinding info).domain = true := by
    cases kind with
    | string => exact read.estimate.string_accepts source.accepted.2.2.2.2 _ _ _
    | character =>
      have character := parsed.character_estimate rfl texts.metadata caller checker flow checked
      rw [character]; rfl
  have flowEq : flow = s.flow ctx before := by
    dsimp only [flow]; rw [scalars.flow_eq, Scope.flow, layout, path]; rfl
  rw [← texts.names, flowEq] at checked
  refine ⟨span, form, ?_⟩
  change ((raw.term.check before.texts caller checker (s.flow ctx before)).bind fun e =>
    if e.accepts (TextCell.ofBinding info).domain then some () else none) = some ()
  rw [checked, Option.bind_some, ite_eq_left accepts]

private theorem textInfoValid {file arguments state before ctx s kind integers read} {v : TextValue} {input : Silver.Source}
    (source : TextObjectSourceAt file arguments state before ctx s kind integers read)
    (fits : v.Fits input (TextCell.ofBinding (read.binding file.prefixBytes state kind)).domain) :
    Compose.BindingInfo.BoundsValid (read.binding file.prefixBytes state kind) (state.names.length + 1) := by
  cases kind with
  | character => exact ⟨show InRange 1 by decide, show InRange 1 by decide, rfl⟩
  | string =>
    let info := read.binding file.prefixBytes state .string
    have accepted := source.accepted.2.2.2.2
    have geometry := (Bool.and_eq_true_iff.mp accepted.2.2.2).2
    refine ⟨?_, ?_, geometry⟩
    all_goals
      by_cases dyn : read.estimate.length.dynamicCount = 1
      · simp only [TextObjectRead.binding, TextObjectRead.nativeValue, textBinding, Compose.ExpressionResult.value, TextEstimate.stringResult,
          dyn, Nat.one_ne_zero, ↓reduceIte, Interval.singleton]
        decide
      · have fixed : info.dynamic = false := by change decide (read.estimate.length.dynamicCount = 1) = false; simp only [dyn, decide_false]
        have same : v.bounds = Compose.BindingInfo.objectBounds info := by
          have body := fits.2
          change (match (TextCell.ofBinding info).domain with | .fixed b => v.bounds = b | .argument => v.bytes.length = input.length) at body
          simpa only [TextCell.ofBinding, fixed, Bool.false_eq_true, ↓reduceIte] using body
        have bounds := fits.1.bounds
        rw [same] at bounds
        first | exact bounds.1 | exact bounds.2.1

theorem TextObjectSourceAt.prefix {file arguments state before ctx s kind integers read input value}
    (source : TextObjectSourceAt file arguments state before ctx s kind integers read)
    (scalars : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (arrays : StoredArrayPrefix file.prefixBytes state before) (texts : StoredTextPrefix state before)
    (fit : TextValue.Fits value input (TextCell.ofBinding (read.binding file.prefixBytes state kind)).domain) :
    let control := read.nextState file.prefixBytes state kind
    let final := (read.row file state s kind).next ctx before ()
    StoredScalarPrefix control final ∧ StoredBooleanPrefix control final ∧ StoredArrayPrefix file.prefixBytes control final ∧
      StoredTextPrefix control final := by
  let info := read.binding file.prefixBytes state kind
  refine ⟨⟨⟨scalars.captured.stored, scalars.captured.high⟩, scalars.mode, scalars.arrays, scalars.count, scalars.scalars, scalars.flags⟩,
    ⟨bits.count, bits.analysis⟩, ⟨arrays.used, arrays.environment⟩, ⟨?_, ?_, ?_⟩⟩
  · change Bindings.put before.texts (state.names.length + 1) (some (TextCell.ofBinding info)) = TextNames.ofBindings (state.names ++ [info])
    rw [texts.names, textNames_append]
  · change (state.names ++ [info]).length ≤ _
    simpa only [List.length_append, List.length_singleton] using Nat.succ_le_of_lt (Nat.lt_of_le_of_ne texts.count source.header.2.1)
  · exact Compose.namesBoundsValid_append texts.metadata (textInfoValid source fit)

theorem TextObjectSourceAt.execute {file arguments state before ctx s kind integers read args stores}
    (source : TextObjectSourceAt file arguments state before ctx s kind integers read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (scalars : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (arrays : StoredArrayPrefix file.prefixBytes state before) (texts : StoredTextPrefix state before)
    (layout : s.layout = localLayout) (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (original : (textObjectIntegers state integers).Original (s.caller ctx before) ExpressionActual.integer)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) (entry : Inputs.Fits args ctx) (fit : Facts.Fits before args stores) :
    let d := read.row file state s kind
    let final := d.next ctx before ()
    let control := read.nextState file.prefixBytes state kind
    ∃ v : TextValue, d.read args stores = some v ∧ v.Fits args.input (TextCell.ofBinding (read.binding file.prefixBytes state kind)).domain ∧
      let out := d.target.installStores stores v
      out.texts (state.names.length + 1) = v ∧ out.frame = stores.frame ∧ final.Fits args out ∧
        Extends before stores final out ∧ Trace ctx args before stores [d] final out ∧
        StoredScalarPrefix control final ∧ StoredBooleanPrefix control final ∧ StoredArrayPrefix file.prefixBytes control final ∧
        StoredTextPrefix control final := by
  obtain ⟨_, form, admitted⟩ := source.row first bound scalars texts layout path original earlier
  obtain ⟨v, ran, matched, afterFit, extension, trace⟩ := Declaration.execute entry fit form admitted
  exact ⟨v, ran, matched, Bindings.put_same .., rfl, afterFit, extension, trace, source.prefix scalars bits arrays texts matched⟩

end Silver.ScalarFunctions.Initializers
