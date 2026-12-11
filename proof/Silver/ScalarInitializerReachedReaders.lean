module

public import Silver.ScalarInitializerLengthRelations
public import Silver.ScalarInitializerSourceEntryChecks
public import Silver.ComposeBooleanTrace
public import Silver.ScalarCallReachedDepth

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Occurrence.Mixed Predicate Compose Packages PackageBindings

/-- The initializer collector retains the parsed Boolean term and its original
occurrences. Branch flow remains available when that term is read as the left
operand of a nested short-circuit expression. -/
def conditionOperand {text : Silver.Source} (g : ConditionGrammar text) (facts : ActiveFlow) : Grammar text BooleanOperand where
  read := fun p => (g.read facts p).map ConditionReading.original
  At := fun p r => ∃ c, g.At facts p c ∧ c.original = r
  recognizes := by
    intro p v bounded
    rw [Option.map_eq_some_iff]
    exact ⟨fun ⟨c, found, same⟩ => ⟨c, (g.recognizes bounded).mp found, same⟩,
      fun ⟨c, found, same⟩ => ⟨c, (g.recognizes bounded).mpr found, same⟩⟩
  bounds := by rintro _ _ bounded ⟨c, parsed, rfl⟩; exact g.bounds bounded parsed

private theorem booleanReadable {left right : Caller} (validity : left.validityAllowed = right.validityAllowed)
    (shape : left.shape = right.shape) (bits : left.booleans = right.booleans) (term : BooleanOperand) :
    term.Readable left → term.Readable right := by
  induction term <;> simp_all [BooleanOperand.Readable, TextRelation.Readable]

private theorem expressionReadable {left right : Caller} (validity : left.validityAllowed = right.validityAllowed)
    (shape : left.shape = right.shape) (bits : left.booleans = right.booleans) (term : ExpressionActual) :
    term.Readable left → term.Readable right := by
  cases term with
  | boolean term => exact booleanReadable validity shape bits term
  | integer | array => exact id

theorem originalCaller {file : OriginalFile} {left right : Caller} (validity : left.validityAllowed = right.validityAllowed)
    (shape : left.shape = right.shape) (bits : left.booleans = right.booleans) {p} {r : ParsedInput ReadExpression}
    (actual : PayloadFacts file left p r) : PayloadFacts file right p r := by
  refine ⟨expressionReadable validity shape bits _ actual.term, actual.unique, ?_, actual.inside, actual.calls⟩
  intro entry member a inside
  exact expressionReadable validity shape bits _ (actual.readable entry member a inside)

noncomputable def storedReaders (file : OriginalFile) (ctx : EntryContext) (s : Scope) (state : ParserState) (before : Facts) :
    StoredReaders file :=
  let grammar := fun c mask => reachedSource file c s.catalog mask (fun facts => ArrayBindings.InitializerCells.flow c facts before.cells)
    (s.earlier (initialState ctx.schema)) (initializerLengths file.prefixBytes c)
  ⟨fun c mask => (grammar c mask).integer .allElements (booleanDeclarationFacts state),
    fun c mask => conditionOperand ((grammar c mask).condition .allElements) (booleanDeclarationFacts state)⟩

theorem storedReachedContext {file : OriginalFile} {ctx state before} (original : file.Valid)
    (stored : StoredPrefix file ctx state before) (bodies : Bodies) (first after : Nat) :
    let c := initializationContext state first after
    ReachedContext (file := file) c (fun f => ArrayBindings.InitializerCells.flow c f before.cells)
      bodies (initializerLengths file.prefixBytes c) := by
  let c := initializationContext state first after
  exact ⟨original, stored.texts.metadata, stored.reader.scalars.contextReady stored.scalars.count,
    fun a b => ArrayBindings.InitializerCells.flow_join c a b _,
    (fun f i op threshold truth low => ArrayBindings.InitializerCells.flow_refine c f _ i op threshold truth
      (Nat.le_trans low stored.scalars.count)), fun _ => rfl, fun _ _ => rfl, initializerLengths_valid _ stored.reader.sizes⟩

/-- The reached expression grammar is instantiated with the actual physical
interval store and its arithmetic refinement laws. Both source masks are kept. -/
theorem storedReaders_original {file : OriginalFile} {ctx s state before}
    (original : file.Valid) (layout : s.layout = localLayout) (stored : StoredPrefix file ctx state before)
    (first after : Nat) (mask : NameSpan) :
    let c := initializationContext state first after
    let g := storedReaders file ctx s state before
    (g.integers c mask).Original (s.caller ctx before) ExpressionActual.integer ∧
    (g.booleans c mask).Original (s.caller ctx before) ExpressionActual.boolean := by
  let c := initializationContext state first after
  let model := fun facts => ArrayBindings.InitializerCells.flow c facts before.cells
  let bodies := s.earlier (initialState ctx.schema)
  let lengths := initializerLengths file.prefixBytes c
  have env := storedReachedContext original stored bodies first after
  have ready : (reachedSource file c s.catalog mask model bodies lengths).Valid c model bodies := reachedDepth_valid env _
  have compatible : ScalarMetadata.OverlayCompatible c.scalarNames c.declarationCount (booleanDeclarationFacts state) :=
    ScalarMetadata.initial_compatible ..
  have bounded := boolean_declaration_facts_bounded state
  have names : (callerAt c).shape = (s.caller ctx before).shape := by
    change state.names.shape = before.texts.shape
    rw [stored.texts.names, (TextNames.ofBindings_describes stored.texts.metadata).shape_eq]
  have bits : (callerAt c).booleans = (s.caller ctx before).booleans := by
    rw [Scope.caller, layout]
    exact stored.bits.analysis
  have validity : (callerAt c).validityAllowed = (s.caller ctx before).validityAllowed := by
    change (decide (state.dynamicFirst ≠ 0) || false) = ctx.hasArguments
    rw [Bool.or_false]
    exact stored.reader.arguments
  constructor
  · intro p v start bound read
    exact originalCaller validity names bits (ready.integer .allElements _ compatible bounded start bound read)
  · rintro p v start bound ⟨r, read, rfl⟩
    exact originalCaller validity names bits ((ready.condition .allElements) start bound compatible bounded read).source

theorem storedObject_original {file : OriginalFile} {arguments ctx s state before row}
    (original : file.Valid) (layout : s.layout = localLayout) (prefixReady : StoredPrefix file ctx state before)
    (read : StoredObject.ReadBy file arguments state before ctx s (storedReaders file ctx s state before) row) :
    row.Original file state (s.caller ctx before) (storedReaders file ctx s state before) := by
  cases row with
  | integer r => exact (storedReaders_original original layout prefixReady _ _ _).1
  | array r => exact ⟨(storedReaders_original original layout prefixReady _ _ _).1,
      (storedReaders_original original layout prefixReady _ _ _).2⟩
  | text k r => exact (storedReaders_original original layout prefixReady _ _ _).1
  | boolean r =>
    let parts := booleanDeclarationParts file.prefixBytes state
    have guards := (readBooleanDeclaration_iff.mp read).ready
    simp only [booleanDeclarationReady, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at guards
    have same := initializationContext_boolean guards.1
    change ((storedReaders file ctx s state before).booleans (booleanDeclarationContext state parts) _).Original _ _
    rw [← same]
    exact (storedReaders_original original layout prefixReady _ _ _).2

/-- Every initializer in the closed header is read by the reached grammar
at its own source state, with the earlier completed local functions. -/
theorem ClosedHeaderAt.originalElaboration {file : OriginalFile} {outer arguments proc header result}
    (parsed : ClosedHeaderAt file.prefixBytes outer arguments proc header) (original : file.Valid)
    (valid : Expressions.ValidState file.prefixBytes outer) (start : file.first ≤ header.position)
    (prior : ExpressionFunctions.Prefix) {schema : StateSchema} (safe : prior.Valid schema)
    (read : let s := closedObjectScope header proc prior
      readStoredObjects .closedLocal file arguments closedContext s (storedReaders file closedContext s) header emptyFacts = some result) :
    let s := closedObjectScope header proc prior
    ObjectElaboration file closedContext emptyFacts closedInputs (freshStores emptyFrame) result
      (readStoredChecks .closedLocal file arguments closedContext s (storedReaders file closedContext s) header emptyFacts) := by
  exact parsed.elaboration valid start prior safe _ (fun base row => storedObject_original original rfl base row) read

theorem singleMainOriginalObjects {bytes : Silver.Source} {position contextFirst : Nat} {s : Scope} {result}
    (valid : (OriginalFile.single bytes).Valid) (first : 1 ≤ position) (bounded : position ≤ bytes.length + 1)
    (layout : s.layout = localLayout) (earlier : EarlierBodiesReady [] s.earlier)
    (read : let file := OriginalFile.single bytes
      let ctx := mainContext [] .empty {} false
      readStoredObjects .main file false ctx s (storedReaders file ctx s) {Compose.initialState with position, contextFirst} emptyFacts = some result)
    (raw : Arguments.Runtime.Arguments) :
    let file := OriginalFile.single bytes
    let ctx := mainContext [] .empty {} false
    ObjectElaboration file ctx emptyFacts (sourceMainInputs [] none raw) (freshStores emptyFrame) result
      (readStoredChecks .main file false ctx s (storedReaders file ctx s) {Compose.initialState with position, contextFirst} emptyFacts) := by
  exact singleMainObjects first bounded layout earlier (fun base row => storedObject_original valid layout base row) read raw

theorem singleMainOriginalArgumentObjects {bytes : Silver.Source} {position contextFirst : Nat} {cursor fallback} {s : Scope} {result}
    (valid : (OriginalFile.single bytes).Valid)
    (arg : readArgument bytes {Compose.initialState with position, contextFirst} = some (fallback, cursor))
    (layout : s.layout = localLayout) (earlier : EarlierBodiesReady [] s.earlier)
    (read : let file := OriginalFile.single bytes
      let ctx := mainContext [] .empty {} true
      let row := argumentRow file {Compose.initialState with position, contextFirst} cursor
      readStoredObjects .main file true ctx s (storedReaders file ctx s) cursor (row.next ctx emptyFacts ()) = some result)
    (raw : Arguments.Runtime.Arguments) :
    let file := OriginalFile.single bytes
    let ctx := mainContext [] .empty {} true
    let entry := {Compose.initialState with position, contextFirst}
    ObjectElaboration file ctx emptyFacts (sourceMainInputs [] (some fallback) raw) (freshStores emptyFrame)
      (result.withHead (argumentRow file entry cursor)) (readAfterArgumentChecks file ctx s (storedReaders file ctx s) entry cursor emptyFacts) := by
  exact singleMainArgumentObjects arg layout earlier (fun base row => storedObject_original valid layout base row) read raw

end Silver.ScalarFunctions.Initializers
