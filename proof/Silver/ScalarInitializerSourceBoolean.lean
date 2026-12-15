module

public import Silver.ScalarInitializerSourceScalar

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages

private theorem booleanHeader_fields {text state arguments} {parts : Compose.BooleanDeclarationParts}
    (ready : Compose.booleanDeclarationReady text state arguments parts = true) :
    Compose.newNameAllowed text state parts.first parts.after arguments = true ∧
    parts.typeAfter ≠ 0 ∧ parts.valueFirst ≠ 0 ∧ state.booleanNames.length ≠ BooleanBindings.maxBindings := by
  simp only [Compose.booleanDeclarationReady, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ready
  exact ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2.1⟩

theorem booleanHeader_extent {text : Source} {state : Compose.ParserState} {arguments}
    (bound : state.position ≤ text.length + 1)
    (ready : Compose.booleanDeclarationReady text state arguments (Compose.booleanDeclarationParts text state) = true) :
    state.position < (Compose.booleanDeclarationParts text state).valueFirst ∧
      (Compose.booleanDeclarationParts text state).valueFirst ≤ text.length + 1 := by
  let typeFirst := Compose.scalarDeclarationTypeFirst text state
  let typeAfter := Compose.fixedAfter text typeFirst "boolean" true
  have fields := booleanHeader_fields ready
  have parts : Compose.booleanDeclarationParts text state =
      ⟨Compose.declarationFirst text state, Compose.declarationAfter text state, Compose.declarationConstantAfter text state,
        typeFirst, typeAfter, Compose.fixedAfter text typeAfter ":=" false⟩ := rfl
  rw [parts] at fields ⊢
  have name := Compose.newNameAllowed_span text state (Compose.declarationFirst text state)
    (Compose.declarationAfter text state) arguments fields.1
  have start := declarationType_extent bound name.2
    (Compose.fixedAfter_nonzero (position := typeFirst) (spelling := "boolean") (word := true) fields.2.1)
  have typeEnd := Compose.Expressions.model_fixed_advances text typeFirst "boolean" true start.2 (by decide) fields.2.1
  have value := Compose.Expressions.model_fixed_advances text typeAfter ":=" false
    (Compose.fixedAfter_result_bound text typeFirst "boolean" true (by decide)) (by decide) fields.2.2.1
  exact ⟨Nat.lt_trans start.1 (Nat.lt_trans typeEnd value),
    Compose.fixedAfter_result_bound text typeAfter ":=" false (by decide)⟩

structure BooleanDeclarationRead where
  value : Mixed.CheckedBoolean
  following : Nat

/-- Scalar Boolean names and previously allocated Boolean array elements
occupy disjoint cells in the same analysis. -/
structure StoredBooleanPrefix (state : Compose.ParserState) (facts : Facts) : Prop where
  count : state.booleanNames.length ≤ BooleanBindings.maxBindings
  analysis : ArrayBindings.booleanAnalysis state.arrayNames.names (BooleanBindings.analysis state.booleanNames) = facts.booleans

def booleanDeclarationGrammar {text : Source} (state : Compose.ParserState)
    (conditions : Predicate.ParseContext → PackageBindings.NameSpan → Mixed.Grammar text BooleanOperand) :=
  let parts := Compose.booleanDeclarationParts text state
  conditions (Compose.booleanDeclarationContext state parts) ⟨0, 0⟩

/-- The declaration tests the written Boolean type, all visible namespaces and
the formal mask before reading its condition with the current physical cells. -/
def readBooleanDeclaration (file : OriginalFile) (arguments : Bool) (state : Compose.ParserState) (before : Facts)
    (ctx : EntryContext) (s : Scope)
    (conditions : Predicate.ParseContext → PackageBindings.NameSpan → Mixed.Grammar file.prefixBytes BooleanOperand) :
    Option BooleanDeclarationRead := do
  let parts := Compose.booleanDeclarationParts file.prefixBytes state
  if Compose.booleanDeclarationReady file.prefixBytes state arguments parts then
    let value ← Mixed.checkBoolean (booleanDeclarationGrammar state conditions) (s.caller ctx before)
      (s.earlier (initialState ctx.schema)) parts.valueFirst (initializerFlow state parts.first parts.after before.cells)
    let following := Compose.fixedAfter file.prefixBytes value.original.after ";" false
    if state.position < following then some ⟨value, following⟩ else none
  else none

def BooleanDeclarationRead.row (file : OriginalFile) (state : Compose.ParserState) (s : Scope)
    (read : BooleanDeclarationRead) : Declaration :=
  let parts := Compose.booleanDeclarationParts file.prefixBytes state
  originalBoolean file ⟨state.position, read.following⟩ s (state.booleanNames.length + 1)
    (decide (parts.constantAfter = 0)) read.value

def BooleanDeclarationRead.nextState (file : OriginalFile) (state : Compose.ParserState) (read : BooleanDeclarationRead) :=
  {Compose.addBooleanBinding state (Compose.booleanDeclarationParts file.prefixBytes state) read.following with
    directUses := state.directUses.withValidityQuery (NativeBoolean.queries (some read.value))
    directCallees := PackageBindings.unionCallees state.directCallees (NativeBoolean.effects (some read.value)).directCallees}

structure BooleanSourceAt (file : OriginalFile) (arguments : Bool) (state : Compose.ParserState)
    (before : Facts) (ctx : EntryContext) (s : Scope)
    (conditions : Predicate.ParseContext → PackageBindings.NameSpan → Mixed.Grammar file.prefixBytes BooleanOperand)
    (read : BooleanDeclarationRead) : Prop where
  ready : Compose.booleanDeclarationReady file.prefixBytes state arguments (Compose.booleanDeclarationParts file.prefixBytes state) = true
  check : let p := Compose.booleanDeclarationParts file.prefixBytes state
    Mixed.checkBoolean (booleanDeclarationGrammar state conditions) (s.caller ctx before) (s.earlier (initialState ctx.schema))
      p.valueFirst (initializerFlow state p.first p.after before.cells) = some read.value
  semicolon : read.following = Compose.fixedAfter file.prefixBytes read.value.original.after ";" false
  advances : state.position < read.following

theorem readBooleanDeclaration_iff {file arguments state before ctx s conditions read} :
    readBooleanDeclaration file arguments state before ctx s conditions = some read ↔
      BooleanSourceAt file arguments state before ctx s conditions read := by
  constructor
  · intro accepted
    dsimp only [readBooleanDeclaration] at accepted
    split at accepted
    · rename_i ready
      obtain ⟨_, checked, result⟩ := Option.bind_eq_some_iff.mp accepted
      split at result
      · rename_i advances
        cases result
        exact ⟨ready, checked, rfl, advances⟩
      · contradiction
    · contradiction
  · rintro ⟨ready, checked, semicolon, advances⟩
    cases read with
    | mk value following =>
      dsimp only at *
      subst following
      dsimp only [readBooleanDeclaration]
      rw [ite_eq_left ready, checked]
      exact ite_eq_left advances

theorem BooleanSourceAt.space {file arguments state before ctx s conditions read}
    (source : BooleanSourceAt file arguments state before ctx s conditions read) (bits : StoredBooleanPrefix state before) :
    state.booleanNames.length < BooleanBindings.maxBindings := by
  exact Nat.lt_of_le_of_ne bits.count (booleanHeader_fields source.ready).2.2.2

theorem BooleanSourceAt.row {file arguments state before ctx s conditions read}
    (source : BooleanSourceAt file arguments state before ctx s conditions read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (prefixRows : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (layout : s.layout = localLayout) (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (original : (booleanDeclarationGrammar state conditions).Original (s.caller ctx before) ExpressionActual.boolean)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) :
    let parts := Compose.booleanDeclarationParts file.prefixBytes state
    Mixed.Facts file (s.caller ctx before) ExpressionActual.boolean parts.valueFirst read.value.original ∧
    (read.row file state s).Form ctx before ∧ (read.row file state s).admit ctx before = some () := by
  let parts := Compose.booleanDeclarationParts file.prefixBytes state
  have extent := booleanHeader_extent bound source.ready
  have checked : Mixed.checkBoolean (booleanDeclarationGrammar state conditions) (s.caller ctx before)
      (s.earlier (initialState ctx.schema)) parts.valueFirst
      (initializerFlow state parts.first parts.after before.cells) = some read.value := source.check
  have flow : initializerFlow state parts.first parts.after before.cells = s.flow ctx before := by
    rw [prefixRows.flow_eq, Scope.flow, layout, path]; rfl
  rw [flow] at checked
  have parsed : (booleanDeclarationGrammar state conditions).At parts.valueFirst read.value.original := by
    obtain ⟨parsed, item, result⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp result
    have same : parsed = read.value.original := congrArg Mixed.CheckedBoolean.original (Option.some.inj result)
    exact ((booleanDeclarationGrammar state conditions).recognizes extent.2).mp (same ▸ item)
  have rhs := (booleanDeclarationGrammar state conditions).bounds extent.2 parsed
  have following : Compose.fixedAfter file.prefixBytes read.value.original.after ";" false ≠ 0 := by
    rw [← source.semicolon]; exact Nat.ne_of_gt (Nat.zero_lt_of_lt source.advances)
  have last : read.value.original.after < read.following := source.semicolon ▸
    Compose.Expressions.model_fixed_advances _ _ ";" false rhs.2 (by decide) following
  have span : file.Contains ⟨state.position, read.following⟩ :=
    ⟨first, source.advances, source.semicolon ▸ Compose.fixedAfter_result_bound _ _ ";" false (by decide)⟩
  have fresh : before.booleans.initialized (state.booleanNames.length + 1) = false := by
    have room := Nat.succ_le_of_lt (source.space bits)
    rw [← bits.analysis, (ArrayBindings.booleanAnalysis_scalar _ _ room).1]
    simp [BooleanBindings.analysis]
  exact (original_boolean_row s (m := decide (parts.constantAfter = 0)) span extent.1 extent.2
    (Nat.le_of_lt last) original earlier fresh checked).2

theorem BooleanSourceAt.prefix {file arguments state before ctx s conditions read}
    (source : BooleanSourceAt file arguments state before ctx s conditions read)
    (prefixRows : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before) :
    let after := (read.row file state s).next ctx before ()
    StoredScalarPrefix (read.nextState file state) after ∧ StoredBooleanPrefix (read.nextState file state) after := by
  have space := source.space bits
  refine ⟨⟨⟨prefixRows.captured.stored, prefixRows.captured.high⟩, prefixRows.mode, prefixRows.arrays,
    prefixRows.count, prefixRows.scalars, prefixRows.flags⟩, ⟨?_, ?_⟩⟩
  · change (state.booleanNames ++ [_]).length ≤ BooleanBindings.maxBindings
    simpa only [List.length_append, List.length_singleton] using Nat.succ_le_of_lt space
  · change ArrayBindings.booleanAnalysis state.arrayNames.names (BooleanBindings.analysis (state.booleanNames ++ [_])) =
      before.booleans.initialize _ _
    rw [ArrayBindings.booleanAnalysis_append_scalar _ _ _ space, bits.analysis]

end Silver.ScalarFunctions.Initializers
