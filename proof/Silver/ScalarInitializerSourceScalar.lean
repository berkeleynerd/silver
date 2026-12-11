module

public import Silver.ScalarInitializerSourceDeclarations
public import Silver.ScalarInitializerDeclarationObservations
public import Silver.ScalarInitializerReaderFlags
public import Silver.ComposeScalarDeclarations
public import Silver.PredicateBodyScanner

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

attribute [local irreducible] ScalarExpression.ArrayGrammar.read Compose.scalarTypeAt Compose.scalarConstraintAt

/-- Initialization_Context restores the pre-widening scalar table after
Context_Of and normalizes the self mask exactly once, including the empty
mask used by a genuine array/slice subreader. -/
def initializationContext (state : Compose.ParserState) (first after : Nat) : Predicate.ParseContext :=
  let valid := 0 < first ∧ first < after
  {Predicate.contextOf ⟨state, false, false⟩ with
    scalarNames := state.scalarNames
    elaborating := true
    maskFirst := if valid then first else 0
    maskAfter := if valid then after else 0}

def initializerFlow (state : Compose.ParserState) (first after : Nat) (cells : ArrayBindings.InitializerCells.Storage) : Predicate.Flow :=
  ArrayBindings.InitializerCells.flow (initializationContext state first after) (Compose.booleanDeclarationFacts state) cells

theorem initializationContext_boolean {text state arguments} {parts : Compose.BooleanDeclarationParts}
    (name : Compose.newNameAllowed text state parts.first parts.after arguments = true) :
    initializationContext state parts.first parts.after = Compose.booleanDeclarationContext state parts := by
  obtain ⟨positive, ordered⟩ := Compose.newNameAllowed_span _ _ _ _ _ name
  simp only [initializationContext, positive, ordered, and_self, ↓reduceIte]
  rfl

theorem initializerFlow_eq (state : Compose.ParserState) (first after : Nat) (cells : ArrayBindings.InitializerCells.Storage) :
    initializerFlow state first after cells = ⟨(Compose.booleanDeclarationFacts state).path,
      ArrayBindings.InitializerCells.projectRanges state.arrayNames.names cells true (ScalarExpression.ranges state.scalarNames)⟩ := by
  unfold initializerFlow Compose.booleanDeclarationFacts
  change ArrayBindings.InitializerCells.flow (initializationContext state first after)
    (Predicate.ActiveFlow.initial (initializationContext state first after).scalarNames _) cells = _
  rw [ArrayBindings.InitializerCells.flow_initial]
  rfl

/-- The compact scalar row is tracked separately from the original package
layout. These fields describe the stored Main/closed-local prefix only. -/
structure StoredScalarPrefix (state : Compose.ParserState) (facts : Facts) : Prop where
  captured : CapturedPrefix emptyRanges facts
  mode : ∀ item ∈ state.arrayNames.names, item.viewSlot = 0
  arrays : ArrayBindings.integerNames state.arrayNames.names = facts.integerArrays
  count : state.scalarNames.length ≤ ArrayBindings.scalarLimit
  scalars : ∀ index, index ≤ ArrayBindings.scalarLimit → ScalarExpression.ranges state.scalarNames index = facts.captured index
  flags : ReaderFlags state.scalarNames facts.scalars.static facts.scalars.refinable

theorem StoredScalarPrefix.flow_eq {state facts} (prefixRows : StoredScalarPrefix state facts) (first after : Nat) :
    initializerFlow state first after facts.cells = ⟨(Compose.booleanDeclarationFacts state).path, facts.captured⟩ := by
  apply prefixRows.captured.stored_flow prefixRows.mode prefixRows.arrays rfl
  · simpa only [Compose.booleanDeclarationFacts, Predicate.ActiveFlow.initial, Predicate.ActiveFlow.count, List.length_map] using prefixRows.count
  · intro i bounded
    simpa only [Compose.booleanDeclarationFacts, Predicate.ActiveFlow.initial_model] using prefixRows.scalars i bounded

theorem StoredScalarPrefix.fresh {state facts} (prefixRows : StoredScalarPrefix state facts)
    (available : state.scalarNames.length ≠ ScalarExpression.maxBindings) :
    facts.FreshInteger (state.scalarNames.length + 1) := by
  have room : state.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit := by
    change state.scalarNames.length ≠ ArrayBindings.scalarLimit at available
    have limit := prefixRows.count
    omega
  apply Facts.freshInteger_slot room
  rw [← prefixRows.scalars _ room]
  simp [ScalarExpression.ranges]

theorem storedScalarPrefix_empty {state : Compose.ParserState} (scalars : state.scalarNames = [])
    (arrays : state.arrayNames.names = []) : StoredScalarPrefix state emptyFacts := by
  refine ⟨initial_capturedPrefix emptyRanges emptyRanges .empty {}, ?_, ?_, ?_, ?_, ?_⟩
  · rw [arrays]; intro _ h; cases h
  · rw [arrays]; rfl
  · rw [scalars]; exact Nat.zero_le _
  · intro i _
    rw [scalars]
    simp [ScalarExpression.ranges, emptyFacts, initialFacts, emptyRanges] <;> omega
  · rw [scalars]
    exact ReaderFlags.empty

structure IntegerHeader where
  name : PackageBindings.NameSpan
  constantAfter : Nat
  typeFirst : Nat
  typeMark : Compose.ScalarConstraintResult
  constraint : Compose.ScalarConstraintResult
  valueFirst : Nat

/-- The header and static subtype constraint end before the mixed RHS. The
old singleton-valued declaration reader is not invoked by this construction. -/
def integerHeader (text : Source) (state : Compose.ParserState) : IntegerHeader :=
  let first := Compose.declarationFirst text state
  let after := Compose.declarationAfter text state
  let constAfter := Compose.declarationConstantAfter text state
  let typeFirst := Compose.scalarDeclarationTypeFirst text state
  let typeMark := Compose.scalarTypeAt text state typeFirst
  let constraint := Compose.scalarConstraintAt text typeMark.after state.scalarNames typeMark.bounds state.arrayNames.table
  ⟨⟨first, after⟩, constAfter, typeFirst, typeMark, constraint, Compose.fixedAfter text constraint.after ":=" false⟩

def IntegerHeader.allowed (head : IntegerHeader) (text : Source) (state : Compose.ParserState) (arguments : Bool) : Bool :=
  Compose.newNameAllowed text state head.name.first head.name.after arguments &&
    decide (head.typeMark.after ≠ 0 ∧ head.constraint.after ≠ 0 ∧ state.scalarNames.length ≠ ScalarExpression.maxBindings) &&
    !Named.nameIs text head.name.first head.name.after ("integer".toList.map Char.toNat) &&
    decide (Compose.lookupName text state.names head.typeFirst head.typeMark.after = 0 ∧
      ScalarExpression.lookup text state.scalarNames head.typeFirst head.typeMark.after = 0 ∧
      ArrayBindings.lookup text state.arrayNames.names head.typeFirst head.typeMark.after = 0 ∧
      ArrayBindings.lookupType text state.arrayNames.types head.typeFirst head.typeMark.after = 0)

theorem IntegerHeader.prefix {head : IntegerHeader} {text state arguments}
    (checked : head.allowed text state arguments = true) :
    Compose.newNameAllowed text state head.name.first head.name.after arguments = true ∧
      head.typeMark.after ≠ 0 ∧ head.constraint.after ≠ 0 ∧ state.scalarNames.length ≠ ScalarExpression.maxBindings := by
  simp only [IntegerHeader.allowed, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact checked.1.1

theorem IntegerHeader.constraint_source {text state arguments} (checked : (integerHeader text state).allowed text state arguments = true) :
    Compose.ScalarObjectConstraintAt text state (Compose.scalarDeclarationTypeFirst text state) (integerHeader text state).constraint := by
  have fields := IntegerHeader.prefix checked
  let p := Compose.scalarDeclarationTypeFirst text state
  let mark := Compose.scalarTypeAt text state p
  exact ⟨Compose.scalarTypeAt_sound text state p fields.2.1,
    Compose.scalarConstraintAt_sound text mark.after state.scalarNames (baseBounds := mark.bounds)
      (arrays := state.arrayNames.table) (Compose.scalarDeclarationTypeAfter_valid text state) fields.2.2.1⟩

private theorem constraint_cursor {text names p bounds arrays result}
    (source : Compose.ScalarConstraintAt (arrays := arrays) text names p bounds result) (bound : p ≤ text.length + 1) :
    p ≤ result.after := by
  cases source with
  | absent => exact Nat.le_refl _
  | present range low separator high _ _ _ _ _ _ _ =>
    have start := Compose.Expressions.model_fixed_advances text p "range" true bound (by decide) range
    have lower := low.cursorBounds
    have mid := Compose.Expressions.model_fixed_advances text _ ".." false lower.2.2 (by decide) separator
    have upper := high.cursorBounds
    exact Nat.le_of_lt (Nat.lt_trans start (Nat.lt_trans lower.2.1 (Nat.lt_trans mid upper.2.1)))

/-- Integer and Boolean object declarations share the original name, colon
and optional constant keyword before the type mark. -/
theorem declarationType_extent {text : Source} {state : Compose.ParserState}
    (bound : state.position ≤ text.length + 1)
    (name : Compose.declarationFirst text state < Compose.declarationAfter text state)
    (typePositive : Compose.scalarDeclarationTypeFirst text state ≠ 0) :
    state.position < Compose.scalarDeclarationTypeFirst text state ∧
      Compose.scalarDeclarationTypeFirst text state ≤ text.length + 1 := by
  let base := if Compose.declarationConstantAfter text state ≠ 0 then Compose.declarationConstantAfter text state
    else Compose.declarationColonAfter text state
  have basePositive : base ≠ 0 := by
    intro zero
    apply typePositive
    change Compose.skipAt text base = 0
    rw [zero]; rfl
  have start : state.position ≤ Compose.declarationFirst text state := (ScalarExpression.skip_bounds text _ bound).1
  have afterBound := Compose.Expressions.model_name_valid text (Compose.declarationFirst text state)
  have colonBound := Compose.fixedAfter_result_bound text (Compose.declarationAfter text state) ":" false (by decide)
  have space : Compose.declarationAfter text state < base ∧ base ≤ text.length + 1 := by
    by_cases present : Compose.declarationConstantAfter text state ≠ 0
    · rw [show base = Compose.declarationConstantAfter text state from ite_eq_left present]
      have colon : Compose.declarationColonAfter text state ≠ 0 := Compose.fixedAfter_nonzero present
      exact ⟨Nat.lt_trans (Compose.Expressions.model_fixed_advances text _ ":" false afterBound (by decide) colon)
        (Compose.Expressions.model_fixed_advances text _ "constant" true colonBound (by decide) present),
        Compose.fixedAfter_result_bound text _ "constant" true (by decide)⟩
    · rw [show base = Compose.declarationColonAfter text state from ite_eq_right present] at basePositive ⊢
      exact ⟨Compose.Expressions.model_fixed_advances text _ ":" false afterBound (by decide) basePositive, colonBound⟩
  have skip := ScalarExpression.skip_bounds text base space.2
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_of_le_of_lt start name) space.1) skip.1, skip.2⟩

/-- The entire type and optional static constraint precede the written
assignment, including a qualified subtype mark and named or aggregate bounds. -/
theorem IntegerHeader.value_extent {text : Source} {state : Compose.ParserState} {arguments}
    (bound : state.position ≤ text.length + 1)
    (checked : (integerHeader text state).allowed text state arguments = true)
    (assignment : (integerHeader text state).valueFirst ≠ 0) :
    state.position < (integerHeader text state).valueFirst ∧ (integerHeader text state).valueFirst ≤ text.length + 1 := by
  let typeFirst := Compose.scalarDeclarationTypeFirst text state
  let mark := Compose.scalarTypeAt text state typeFirst
  have fields := IntegerHeader.prefix checked
  have markOk : mark.after ≠ 0 := fields.2.1
  have ref := (Compose.scalarTypeAt_after text state typeFirst).resolve_left markOk
  have refOk : (QualifiedNames.read text typeFirst).after ≠ 0 := fun zero => markOk (ref.trans zero)
  have typePositive : typeFirst ≠ 0 := by
    intro zero
    rw [zero] at refOk
    exact refOk rfl
  have name := Compose.newNameAllowed_span _ _ _ _ _ fields.1
  have start := declarationType_extent bound name.2 typePositive
  have typeNext : typeFirst < mark.after := by
    rw [show mark.after = _ from ref]
    exact (QualifiedNames.read_success text typeFirst start.2 refOk).2.2.1
  have typeBound := Compose.scalarTypeAt_position_valid text state typeFirst
  have constraint := (IntegerHeader.constraint_source checked).constraint
  have last := constraint_cursor constraint typeBound
  have constraintBound := Compose.scalarConstraintAt_position_valid text mark.after state.scalarNames
    (baseBounds := mark.bounds) (arrays := state.arrayNames.table) typeBound
  have finish := Compose.Expressions.model_fixed_advances text _ ":=" false constraintBound (by decide) assignment
  exact ⟨Nat.lt_trans start.1 (Nat.lt_trans typeNext (Nat.lt_of_le_of_lt last finish)),
    Compose.scalarDeclarationValuePosition_valid text state⟩

def IntegerHeader.binding (head : IntegerHeader) (caller : Caller) (read : Mixed.CheckedInteger) : ScalarExpression.Binding :=
  {first := head.name.first, after := head.name.after, bounds := read.bounds,
   isStatic := decide (head.constantAfter ≠ 0) && read.original.value.term.isStatic caller.analysis.static,
   declaredBounds := head.constraint.bounds, mutable := decide (head.constantAfter = 0)}

structure IntegerDeclarationRead where
  head : IntegerHeader
  value : Mixed.CheckedInteger
  following : Nat

def IntegerHeader.grammar {text : Source} (head : IntegerHeader) (state : Compose.ParserState)
    (integers : Predicate.ParseContext → PackageBindings.NameSpan → Mixed.Grammar text IntegerOperand) :=
  integers (initializationContext state head.name.first head.name.after) head.name

/-- Recognition uses the pre-widening table and the physical interval store
for the initializer and masks the full declaration name in nested calls. -/
def readIntegerDeclaration (file : OriginalFile) (arguments : Bool) (state : Compose.ParserState) (before : Facts)
    (ctx : EntryContext) (s : Scope)
    (integers : Predicate.ParseContext → PackageBindings.NameSpan → Mixed.Grammar file.prefixBytes IntegerOperand) : Option IntegerDeclarationRead := do
  let head := integerHeader file.prefixBytes state
  if head.allowed file.prefixBytes state arguments = true ∧ head.valueFirst ≠ 0 then
    let g := head.grammar state integers
    let value ← Mixed.checkInteger g (s.caller ctx before) (s.earlier (initialState ctx.schema)) head.valueFirst
      (initializerFlow state head.name.first head.name.after before.cells)
    let following := Compose.fixedAfter file.prefixBytes value.original.after ";" false
    if state.position < following ∧ (!value.bounds.isEmpty && value.bounds.included head.constraint.bounds) = true then
      some ⟨head, value, following⟩ else none
  else none

def IntegerDeclarationRead.nextState (read : IntegerDeclarationRead) (caller : Caller) (state : Compose.ParserState) : Compose.ParserState :=
  {state with
    position := read.following
    directUses := state.directUses.withValidityQuery
      (ReadEffects.queries (.integer read.value.original.value.term) read.value.original.value.entries)
    directCallees := PackageBindings.unionCallees state.directCallees
      (ReadEffects.directCallees (.integer read.value.original.value.term) read.value.original.value.entries)
    scalarNames := state.scalarNames ++ [read.head.binding caller read.value]}

def IntegerDeclarationRead.row (file : OriginalFile) (state : Compose.ParserState) (s : Scope) (read : IntegerDeclarationRead) : Declaration :=
  originalInteger file ⟨state.position, read.following⟩ s (state.scalarNames.length + 1)
    (decide (read.head.constantAfter = 0)) read.head.constraint.bounds read.value

structure IntegerSourceAt (file : OriginalFile) (arguments : Bool) (state : Compose.ParserState)
    (before : Facts) (ctx : EntryContext) (s : Scope)
    (integers : Predicate.ParseContext → PackageBindings.NameSpan → Mixed.Grammar file.prefixBytes IntegerOperand)
    (read : IntegerDeclarationRead) : Prop where
  header : read.head = integerHeader file.prefixBytes state
  visible : read.head.allowed file.prefixBytes state arguments = true
  assignment : read.head.valueFirst ≠ 0
  check : Mixed.checkInteger (read.head.grammar state integers) (s.caller ctx before) (s.earlier (initialState ctx.schema))
    read.head.valueFirst (initializerFlow state read.head.name.first read.head.name.after before.cells) = some read.value
  semicolon : read.following = Compose.fixedAfter file.prefixBytes read.value.original.after ";" false
  advances : state.position < read.following
  included : (!read.value.bounds.isEmpty && read.value.bounds.included read.head.constraint.bounds) = true

theorem readIntegerDeclaration_iff {file arguments state before ctx s integers read} :
    readIntegerDeclaration file arguments state before ctx s integers = some read ↔
      IntegerSourceAt file arguments state before ctx s integers read := by
  constructor
  · intro accepted
    dsimp only [readIntegerDeclaration] at accepted
    split at accepted
    · rename_i header
      obtain ⟨value, checked, outcome⟩ := Option.bind_eq_some_iff.mp accepted
      split at outcome
      · rename_i result
        cases outcome
        exact ⟨rfl, header.1, header.2, checked, rfl, result.1, result.2⟩
      · contradiction
    · contradiction
  · rintro ⟨head, visible, assignment, checked, semicolon, advances, included⟩
    cases read with
    | mk header value following =>
      dsimp only at *
      subst header following
      dsimp only [readIntegerDeclaration]
      rw [ite_eq_left ⟨visible, assignment⟩, checked]
      exact ite_eq_left ⟨advances, included⟩

private theorem checkedInteger_at {g : Mixed.Grammar text IntegerOperand} {caller bodies p flow value}
    (bound : p ≤ text.length + 1) (accepted : Mixed.checkInteger g caller bodies p flow = some value) :
    g.At p value.original := by
  obtain ⟨original, read, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨bounds, _, outcome⟩ := Option.bind_eq_some_iff.mp rest
  cases outcome
  exact (g.recognizes bound).mp read

/-- The declaration reader supplies its own header, allocation, initializer
occurrences and checking interval. Runtime operands use the same source unit
and the values that exist immediately before this declaration. -/
theorem IntegerSourceAt.row {file arguments state before ctx s integers read}
    (source : IntegerSourceAt file arguments state before ctx s integers read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (prefixRows : StoredScalarPrefix state before) (layout : s.layout = localLayout)
    (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (original : (read.head.grammar state integers).Original (s.caller ctx before) ExpressionActual.integer)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) :
    Compose.ScalarObjectConstraintAt file.prefixBytes state (Compose.scalarDeclarationTypeFirst file.prefixBytes state) read.head.constraint ∧
      Mixed.Facts file (s.caller ctx before) ExpressionActual.integer read.head.valueFirst read.value.original ∧
      (read.row file state s).Form ctx before ∧ (read.row file state s).admit ctx before = some read.value.bounds := by
  have fields := IntegerHeader.prefix source.visible
  have allowed := source.header ▸ source.visible
  have extent := IntegerHeader.value_extent bound allowed (source.header ▸ source.assignment)
  rw [← source.header] at extent
  have parsed := checkedInteger_at extent.2 source.check
  have rhs := (read.head.grammar state integers).bounds extent.2 parsed
  have following : Compose.fixedAfter file.prefixBytes read.value.original.after ";" false ≠ 0 := by
    rw [← source.semicolon]; exact Nat.ne_of_gt (Nat.zero_lt_of_lt source.advances)
  have last : read.value.original.after < read.following := source.semicolon ▸
    Compose.Expressions.model_fixed_advances _ _ ";" false rhs.2 (by decide) following
  have span : file.Contains ⟨state.position, read.following⟩ := ⟨first, source.advances, source.semicolon ▸
    Compose.fixedAfter_result_bound _ _ ";" false (by decide)⟩
  have flow : initializerFlow state read.head.name.first read.head.name.after before.cells = s.flow ctx before := by
    rw [prefixRows.flow_eq, Scope.flow, layout, path] <;> rfl
  have checked := source.check
  rw [flow] at checked
  have formed := original_integer_row s (span := ⟨state.position, read.following⟩) (decide (read.head.constantAfter = 0))
    span extent.1 extent.2 (Nat.le_of_lt last) original earlier (prefixRows.fresh fields.2.2.2) checked source.included
  exact ⟨source.header ▸ IntegerHeader.constraint_source allowed, formed.2⟩

/-- The parser appends at the same native scalar slot as the ordered row.
The full range function still agrees, including every prior scalar and
physical array cell needed by later declarations. -/
theorem StoredScalarPrefix.integer {file arguments state before ctx s integers read}
    (prefixRows : StoredScalarPrefix state before) (source : IntegerSourceAt file arguments state before ctx s integers read) :
    StoredScalarPrefix (read.nextState (s.caller ctx before) state) ((read.row file state s).next ctx before read.value.bounds) := by
  have available := (IntegerHeader.prefix source.visible).2.2.2
  change state.scalarNames.length ≠ ArrayBindings.scalarLimit at available
  have count := prefixRows.count
  have room : state.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit := by omega
  refine ⟨⟨prefixRows.captured.stored, ?_⟩, prefixRows.mode, prefixRows.arrays, ?_, ?_, ?_⟩
  · intro i high
    change put before.captured (state.scalarNames.length + 1) _ i = _
    rw [put, ite_eq_right (by omega : i ≠ state.scalarNames.length + 1)]
    exact prefixRows.captured.high i high
  · change (state.scalarNames ++ [_]).length ≤ _
    simpa only [List.length_append, List.length_singleton] using room
  · intro i low
    change ScalarExpression.ranges (state.scalarNames ++ [read.head.binding _ read.value]) i =
      put before.captured (state.scalarNames.length + 1) (some read.value.bounds) i
    rw [ScalarExpression.ranges_append]
    by_cases fresh : i = state.scalarNames.length + 1
    · rw [put, put, ite_eq_left fresh, ite_eq_left fresh]; rfl
    · rw [put, put, ite_eq_right fresh, ite_eq_right fresh]; exact prefixRows.scalars i low
  · let caller := s.caller ctx before
    change ReaderFlags (state.scalarNames ++ [read.head.binding caller read.value])
      (put before.scalars.static (state.scalarNames.length + 1)
        (!(decide (read.head.constantAfter = 0)) && read.value.original.value.term.isStatic caller.analysis.static))
      (put before.scalars.refinable (state.scalarNames.length + 1)
        (decide (read.head.constantAfter = 0) || decide (read.value.bounds.lower < read.value.bounds.upper)))
    simpa only [IntegerHeader.binding, ne_eq, decide_not] using
      prefixRows.flags.append (read.head.binding caller read.value)

end Silver.ScalarFunctions.Initializers
