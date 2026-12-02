module

public import Silver.ScalarInitializerHeaderExpressionWorkers
public import Silver.ScalarInitializerClosedRoutineCalls
public import Silver.ScalarInitializerClosedFrameValidity
public import Silver.ScalarCallRoutineCatalogRepresentation

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached ExpressionFunctions

/-- Each closed local initializer is run before new formal parameters are
bound, with the declaration cursor, catalogue, and input cells of its own row. -/
inductive ClosedLocalCalls (w : PhysicalWorkers) {file : OriginalFile} {arguments} {s : Scope} {readers} :
    {state : ParserState} → {before : Facts} → {result : StoredBlock} →
      StoredObjectsAt .closedLocal file arguments closedContext s readers state before result → Prop
  | done {state before pos began} : ClosedLocalCalls w (StoredObjectsAt.done (state := state) (before := before) pos began)
  | step {state : ParserState} {before : Facts} {selected : {r : StoredObject // r.ReadBy file arguments state before closedContext s (readers state before)}} {tail pos no read advanced}
      {more : StoredObjectsAt .closedLocal file arguments closedContext s readers
        (selected.val.control file state (s.caller closedContext before)) (selected.val.after file state s closedContext before) tail} :
      HeaderReaders w file state before.cells s.catalog → ClosedLocalCalls w more →
      ClosedLocalCalls w (StoredObjectsAt.step pos no read advanced more)

private theorem closedWalk {file : OriginalFile} {arguments s state before result} (physical : PhysicalLibrary)
    (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (read : StoredObjectsAt .closedLocal file arguments closedContext s (storedReaders file closedContext s) state before result)
    (layout : s.layout = localLayout) (earlier : EarlierBodiesReady closedContext.schema s.earlier)
    (library : s.catalog.library = {}) (validLocals : FunctionBindings.ValidMetadata file.prefixBytes s.catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes s.catalog.subtypes)
    (formals : Visibility.FormalNamesTyped s.catalog.formals)
    (parser : Expressions.ValidState file.prefixBytes state) (first : file.first ≤ state.position)
    (stored : StoredPrefix file closedContext state before) {stores} (fits : before.Fits closedInputs stores)
    (cells : ArrayBindings.Native.StorageType before.cells) : ClosedLocalCalls physical.toPhysicalWorkers read := by
  induction read generalizing stores with
  | done pos began => exact .done (pos := pos) (began := began)
  | @step state before selected tail pos absent chosen advanced rest ih =>
    let cat := s.catalog
    have typed : cat.library.Typed := by rw [show cat.library = {} from library]; simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
    have reads := headerReaders physical original legal parser stored fits cells cat (signatureRows cat state.arrayNames.types)
      [] emptyFrame validLocals subtypes (library ▸ Nat.zero_le _) typed formals (signatureRows_match ..) (by rw [library]; rfl)
      (singleDeclarations_match _ _ library)
    have checked := selected.val.step selected.property first parser.1 stored layout
      (storedObject_original original layout stored selected.property) earlier
    obtain ⟨v, _, found, fit, _, _⟩ := Declaration.execute closedInputs_fit fits checked.form checked.admitted
    have next := checked.nextPrefix fits found
    refine .step (pos := pos) (no := absent) (read := chosen) (advanced := advanced) reads
      (ih ?_ (Nat.le_trans first (Nat.le_of_lt checked.span.2.1)) next fit ?_)
    · have staged := selected.property
      rcases closedReadKind chosen with ⟨r, kind⟩ | ⟨r, kind⟩ <;> rw [kind] at staged ⊢
      · exact ((readIntegerDeclaration_iff.mp staged).nextValid parser stored.reader.scalars).1
      · exact (readBooleanDeclaration_iff.mp staged).nextValid parser
    · rcases closedReadKind chosen with ⟨r, kind⟩ | ⟨r, kind⟩ <;> rw [kind] <;> exact cells

theorem closedLocalWorkers {file : OriginalFile} {outer arguments proc header prior result} (physical : PhysicalLibrary)
    (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (start : ClosedHeaderAt file.prefixBytes outer arguments proc header)
    (outerValid : Expressions.ValidState file.prefixBytes outer) (parser : Expressions.ValidState file.prefixBytes header)
    (first : file.first ≤ header.position) {schema : Packages.StateSchema} (safe : prior.Valid schema)
    (read : let s := closedObjectScope header proc prior
      readStoredObjects .closedLocal file arguments closedContext s (storedReaders file closedContext s) header emptyFacts = some result) :
    ClosedLocalCalls physical.toPhysicalWorkers (readStoredObjects_source read) := by
  let s := closedObjectScope header proc prior
  have library : s.catalog.library = {} := by cases proc <;> rfl
  have locals : s.catalog.locals = header.functions := by cases proc <;> rfl
  have subtypes : s.catalog.subtypes = header.subtypeNames := by cases proc <;> rfl
  have earlier : EarlierBodiesReady closedContext.schema s.earlier := by
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro frame fit id body selected allowed
    exact prior.closed_sound safe selected allowed
  have cells : ArrayBindings.Native.StorageType emptyFacts.cells := by
    intro slot _ _
    rw [show emptyFacts.cells = ArrayBindings.InitializerCells.ofList [] from rfl,
      ArrayBindings.InitializerCells.ofList_default [] slot (Nat.zero_le _)]
    decide
  have formals : Visibility.FormalNamesTyped s.catalog.formals := by
    cases proc
    · exact RoutineCatalogNative.function_formals_typed legal parser
    · exact RoutineCatalogNative.procedure_formals_typed legal parser
  exact closedWalk physical original legal (readStoredObjects_source read) rfl earlier library
    (locals ▸ parser.functions) (subtypes ▸ parser.2.2.2.2.2.2.2.1) formals parser first (start.entry outerValid).2
    (emptyFacts_fits closedInputs) cells

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
