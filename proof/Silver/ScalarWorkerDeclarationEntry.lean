module

public import Silver.ScalarWorkerDeclarationScan
public import Silver.ScalarInitializerMainHeaderCalls

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ConditionNative.Reached

/-- At each reached declaration the local and package catalogues determine
the workers' domains. The optional argument contributes its original fallback
to the fitting store. It allocates a text binding and preserves the cells. -/
def WorkersAt (lib : PhysicalLibrary) (body : ClosedBody) (file : OriginalFile)
    (info : PackageBindings.Metadata) : Prop :=
  ∀ (option : Option Source) (s : MainWalk.Cursor) {stores : Stores},
    let p := originalMain file info.stateSchema .empty {} option info
    SourceFrame p s → Ready p s → s.facts.Fits (sourceMainInputs info.stateSchema option []) stores →
      ArrayBindings.Native.StorageType s.facts.cells →
      Operands lib file s.parser s.facts.cells (mainCatalog s.parser info) ∧ RoutineResults lib.toPhysicalWorkers body p s

theorem headerPositive {text : Source} {s : ParserState} {arguments : Bool}
    (present : (if arguments then argumentAt text s else s).position ≠ 0) : s.position ≠ 0 := by
  cases arguments with
  | false => exact present
  | true =>
    intro zero
    have absent : (argumentParts text s).first = 0 := by
      simp only [argumentParts, argumentFirst, zero, skipAt, ite_true]
    have denied : newNameAllowed text s (argumentParts text s).first (argumentParts text s).after true = false := by
      simp [newNameAllowed, absent]
    have rejected : argumentAt text s = invalidState := by simp [argumentAt, denied]
    exact present (congrArg ParserState.position rejected)

theorem fromCursor {lib : PhysicalLibrary} {body file info option} (valid : file.Valid)
    (schema : info.stateSchema.Valid) (workers : WorkersAt lib body file info) {s : MainWalk.Cursor} {stores : Stores}
    (frame : SourceFrame (originalMain file info.stateSchema .empty {} option info) s)
    (ready : Ready (originalMain file info.stateSchema .empty {} option info) s)
    (fits : s.facts.Fits (sourceMainInputs info.stateSchema option []) stores)
    (typed : ArrayBindings.Native.StorageType s.facts.cells) :
    WorkerScanner.readDeclarations lib.toPhysicalWorkers body file (Cursor.state s) option.isSome info =
      declarations (originalMain file info.stateSchema .empty {} option info) (Cursor.state s) := by
  let q := sourceProgram file info.stateSchema .empty {} option info
  let p := originalMain file info.stateSchema .empty {} option info
  apply scan_eq (p := p) (s := s) valid (sourceMainInputs_fit schema .empty {} option [])
    _ _ frame ready fits typed
  intro cursor current carried reached fit types
  obtain ⟨operands, routines⟩ := workers option cursor carried reached fit types
  exact ⟨operands, PhysicalText.mainOperands (p := q) (s := cursor) valid reached.objects
      (MainCatalog.At.matched (p := q) (s := cursor) carried.functions) carried.first carried.valid.1,
    sourceCallables valid carried.first reached carried.toNativeFrame rfl rfl, routines⟩

/-- The physical Read_Declarations starts after the optional argument. Even
a rejected declaration list is compared from this reached header. -/
theorem afterHeader {lib : PhysicalLibrary} {body file info} (valid : file.Valid)
    (legal : Expressions.ValidText file.prefixBytes) (schema : info.stateSchema.Valid)
    (workers : WorkersAt lib body file info) (arguments : Bool) {s : MainWalk.Cursor} {stores : Stores}
    (stored : StoredPrefix file (mainContext info.stateSchema .empty {} false) s.parser s.facts)
    (safe : s.functions.Valid info.stateSchema) (earlier : s.procedures.Valid)
    (frame : ∀ option, SourceFrame (originalMain file info.stateSchema .empty {} option info) s)
    (fits : ∀ option, s.facts.Fits (sourceMainInputs info.stateSchema option []) stores)
    (typed : ArrayBindings.Native.StorageType s.facts.cells)
    (present : (if arguments then argumentAt file.prefixBytes s.parser else s.parser).position ≠ 0) :
    let chosen := if arguments then argumentAt file.prefixBytes s.parser else s.parser
    WorkerScanner.readDeclarations lib.toPhysicalWorkers body file ⟨chosen, s.facts.cells⟩ arguments info =
      MainPhysical.readDeclarations file ⟨chosen, s.facts.cells⟩ arguments info := by
  cases arguments with
  | false =>
    exact fromCursor (option := none) valid schema workers (frame none) ⟨stored, safe, earlier⟩ (fits none) typed
  | true =>
    let cursor := argumentAt file.prefixBytes s.parser
    obtain ⟨fallback, parsed⟩ := Compose.argument_sound _ _ (show cursor.position ≠ 0 from present)
    let p := originalMain file info.stateSchema .empty {} (some fallback) info
    let next := argumentCursor p s cursor
    have arg := argument_source_row (file := file) (ctx := p.context) rfl stored.texts.names (readArgument_iff.mpr parsed)
    have entry := sourceMainInputs_fit schema .empty {} (some fallback) []
    have ready : Ready p next := ⟨arg.storedPrefix stored.scalars stored.bits stored.arrays stored.texts.metadata
      stored.subtypes rfl rfl stored.reader.scalars, safe, earlier⟩
    obtain ⟨_, _, _, nextFit, _, _⟩ := Initializers.Declaration.execute entry (fits (some fallback)) arg.form arg.admitted
    exact fromCursor (option := some fallback) (s := next) valid schema workers
      (afterArgumentFrame legal (frame (some fallback)) parsed) ready nextFit typed

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
