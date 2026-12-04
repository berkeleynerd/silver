module

public import Silver.ScalarWorkerDeclarationOperands
public import Silver.ScalarInitializerClosedLocalWorkers
public import Silver.ScalarWorkerStaticBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached ExpressionFunctions

theorem operandsOfHeader {lib : PhysicalLibrary} {file state} {before : Facts} {ctx catalog}
    (readers : HeaderReaders lib.toPhysicalWorkers file state before.cells catalog)
    (legal : Expressions.ValidText file.prefixBytes) (parser : Expressions.ValidState file.prefixBytes state)
    (stored : StoredPrefix file ctx state before) (typed : ArrayBindings.Native.StorageType before.cells)
    (locals : FunctionBindings.ValidMetadata file.prefixBytes catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes catalog.subtypes)
    (within : catalog.library.completed ≤ catalog.library.routines.length) (libraryTyped : catalog.library.Typed)
    (formals : Visibility.FormalNamesTyped catalog.formals) :
    Operands lib file state before.cells catalog := by
  refine ⟨readers, ?_⟩
  intro first after c self mask masked
  have native : OuterReadiness.ValidState file.prefixBytes state := ⟨parser, stored.reader.scalars, stored.texts.metadata⟩
  have valid := initializerContext_valid (state := state) (first := first) (after := after) native self
  exact ⟨⟨legal, valid, locals, subtypes, within, masked, typed, libraryTyped, formals, True.intro⟩, Nat.zero_le _,
    ⟨boolean_declaration_facts_bounded state, stored.reader.scalars.initial parser.2.2.2.2.2.1 _⟩, rfl⟩

/-- Function_Local_At and Procedure_Local_At try the scalar header and
then the Boolean header on the very same pre-declaration state. -/
def closedDeclaration (w : PhysicalWorkers) (text : Source) (state : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (arguments : Bool) (catalog : Visibility.Catalog) : ParserState :=
  let scalar := StaticHeaders.integerDeclaration w (integer w state) text state cells arguments catalog
  if scalar.position ≠ 0 then scalar else NativeBoolean.run (condition w state) text state cells arguments catalog

theorem closedDeclaration_eq {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (entered : file.first ≤ state.position) (bounded : state.position ≤ file.prefixBytes.length + 1) (arguments : Bool) :
    closedDeclaration lib.toPhysicalWorkers file.prefixBytes state cells arguments catalog =
      ClosedPhysical.declaration file state cells arguments catalog := by
  unfold closedDeclaration ClosedPhysical.declaration
  obtain ⟨legal, names, arrays, _⟩ := h.staticDomain
  rw [StaticHeaders.integerDeclaration_eq lib _ legal names arrays]
  rw [integerDeclaration h entered bounded arguments, booleanDeclaration h entered bounded arguments]

def closedScan (w : PhysicalWorkers) (file : OriginalFile) (arguments : Bool) (catalog : Visibility.Catalog)
    (cells : ArrayBindings.InitializerCells.Storage) :=
  MainDispatch.scan file.prefixBytes (fun state => closedDeclaration w file.prefixBytes state cells arguments catalog)

def closedLocals (w : PhysicalWorkers) (invocation : OriginalFile) (text : Source) (frame : ParserState)
    (arguments : Bool) (catalog : Visibility.Catalog) : ParserState :=
  closedScan w (CatalogOperands.fileAt invocation text) arguments catalog emptyFacts.cells (remainingAt text frame.position + 1) frame

attribute [local irreducible] closedDeclaration ClosedPhysical.declaration

private theorem closedScan_eq (lib : PhysicalLibrary) {file : OriginalFile} (valid : file.Valid)
    (legal : Expressions.ValidText file.prefixBytes) (s : Scope) (layout : s.layout = localLayout)
    (earlier : EarlierBodiesReady closedContext.schema s.earlier) (library : s.catalog.library = {})
    (locals : FunctionBindings.ValidMetadata file.prefixBytes s.catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes s.catalog.subtypes)
    (formals : Visibility.FormalNamesTyped s.catalog.formals)
    (arguments : Bool) (fuel : Nat) {state : ParserState} {before : Facts} {stores : Stores}
    (entered : file.first ≤ state.position) (parser : Expressions.ValidState file.prefixBytes state)
    (stored : StoredPrefix file closedContext state before) (matched : CatalogOperands.Matched closedContext s state)
    (fits : before.Fits closedInputs stores) (typed : ArrayBindings.Native.StorageType before.cells) :
    closedScan lib.toPhysicalWorkers file arguments s.catalog before.cells fuel state =
      ClosedPhysical.scan file arguments s.catalog before.cells fuel state := by
  induction fuel generalizing state before stores with
  | zero => simp only [closedScan, ClosedPhysical.scan, MainDispatch.scan]
  | succ n ih =>
    simp only [closedScan, ClosedPhysical.scan, MainDispatch.scan]
    by_cases zero : state.position = 0
    · simp only [zero, ↓reduceIte]
    by_cases done : fixedAfter file.prefixBytes state.position "begin" true ≠ 0
    · simp only [ite_eq_right zero, ite_eq_left done]
    simp only [ite_eq_right zero, ite_eq_right done]
    have libraryTyped : s.catalog.library.Typed := by
      rw [library]
      simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
    have within : s.catalog.library.completed ≤ s.catalog.library.routines.length := library ▸ Nat.zero_le _
    have reads := headerReaders lib valid legal parser stored fits typed s.catalog (signatureRows s.catalog state.arrayNames.types)
      [] emptyFrame locals subtypes within libraryTyped formals (signatureRows_match ..) (by rw [library]; rfl)
      (Single.singleDeclarations_match _ _ library)
    have inputsAt := operandsOfHeader reads legal parser stored typed locals subtypes within libraryTyped formals
    rw [closedDeclaration_eq inputsAt entered parser.1 arguments]
    by_cases failed : (ClosedPhysical.declaration file state before.cells arguments s.catalog).position = 0
    · simp only [failed, ↓reduceIte]
    simp only [ite_eq_right failed]
    have step := ClosedPhysical.declaration_project valid stored layout matched entered parser.1 arguments
    cases parsed : readStoredObject .closedLocal file arguments state before closedContext s
        (storedReaders file closedContext s state before) with
    | none =>
      rw [parsed] at step
      exact False.elim (failed (congrArg ParserState.position step))
    | some row =>
      rw [parsed] at step
      let next := row.val.control file state (s.caller closedContext before)
      let facts := row.val.after file state s closedContext before
      change ClosedPhysical.declaration file state before.cells arguments s.catalog = next at step
      have fields : next.arrayNames.types = state.arrayNames.types ∧ facts.cells = before.cells := by
        rcases closedReadKind parsed with ⟨value, kind⟩ | ⟨value, kind⟩ <;>
          dsimp only [next, facts] <;> rw [kind] <;> exact ⟨rfl, rfl⟩
      have nextParser : Expressions.ValidState file.prefixBytes next := by
        have reading := row.property
        rcases closedReadKind parsed with ⟨value, kind⟩ | ⟨value, kind⟩ <;>
          dsimp only [next] <;> rw [kind] at reading ⊢
        · exact ((readIntegerDeclaration_iff.mp reading).nextValid parser stored.reader.scalars).1
        · exact (readBooleanDeclaration_iff.mp reading).nextValid parser
      have checked := row.val.step row.property entered parser.1 stored layout
        (storedObject_original valid layout stored row.property) earlier
      obtain ⟨value, _, observed, fitsNext, _, _⟩ :=
        Initializers.Declaration.execute closedInputs_fit fits checked.form checked.admitted
      have nextStored := checked.nextPrefix fits observed
      have nextMatch : CatalogOperands.Matched closedContext s next := by
        unfold CatalogOperands.Matched
        rw [fields.1]
        exact matched
      rw [step, ← fields.2]
      exact ih (Nat.le_trans entered (Nat.le_of_lt checked.span.2.1)) nextParser nextStored nextMatch fitsNext
        (fields.2 ▸ typed)

/-- Locals can reject before a function or procedure reaches its body. The
entry facts come from its source header, independent of the local scan result. -/
theorem closedLocals_eq (lib : PhysicalLibrary) {file : OriginalFile} {outer arguments proc header}
    (source : ClosedHeaderAt file.prefixBytes outer arguments proc header) (valid : file.Valid)
    (legal : Expressions.ValidText file.prefixBytes) (outerValid : Expressions.ValidState file.prefixBytes outer)
    (parser : Expressions.ValidState file.prefixBytes header) (first : file.first ≤ header.position)
    (prior : Prefix) {schema : Packages.StateSchema} (safe : prior.Valid schema) (matched : prior.Matches header) :
    let cat := (closedObjectScope header proc prior).catalog
    closedLocals lib.toPhysicalWorkers file file.prefixBytes header arguments cat =
      ClosedPhysical.locals file file.prefixBytes header arguments cat := by
  let s := closedObjectScope header proc prior
  have earlier : EarlierBodiesReady closedContext.schema s.earlier := by
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro frame fit id body selected allowed
    exact prior.closed_sound safe selected allowed
  have library : s.catalog.library = {} := by cases proc <;> rfl
  have locals : s.catalog.locals = header.functions := by cases proc <;> rfl
  have subtypes : s.catalog.subtypes = header.subtypeNames := by cases proc <;> rfl
  have formals : Visibility.FormalNamesTyped s.catalog.formals := by
    cases proc
    · exact RoutineCatalogNative.function_formals_typed legal parser
    · exact RoutineCatalogNative.procedure_formals_typed legal parser
  have empty : ArrayBindings.Native.StorageType emptyFacts.cells := by
    intro slot _ _
    rw [show emptyFacts.cells = ArrayBindings.InitializerCells.ofList [] from rfl,
      ArrayBindings.InitializerCells.ofList_default [] slot (Nat.zero_le _)]
    decide
  simp only [closedLocals, ClosedPhysical.locals, CatalogOperands.fileAt, ↓reduceIte]
  exact closedScan_eq lib valid legal s rfl earlier library (locals ▸ parser.functions)
    (subtypes ▸ parser.2.2.2.2.2.2.2.1) formals arguments _ first parser (source.entry outerValid).2
    (ClosedPhysical.closedMatched header proc prior matched) (emptyFacts_fits closedInputs) empty

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
