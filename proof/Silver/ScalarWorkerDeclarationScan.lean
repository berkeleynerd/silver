module

public import Silver.ScalarWorkerDeclarationCalls
public import Silver.ScalarInitializerPhysicalHeaderWalk
public import Silver.ScalarInitializerMainSourceExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached MainWalk

/-- Both callable helpers are attempted on the incoming Main frame before
Declaration_At selects the first positive arm. -/
structure RoutineResults (w : PhysicalWorkers) (body : ClosedBody) (p : MainWalk.Program) (s : MainWalk.Cursor) : Prop where
  function : FunctionBodyNative.declaration (functions w body p.file) p.file.prefixBytes s.parser p.arguments =
    FunctionBodyNative.declaration p.function p.file.prefixBytes s.parser p.arguments
  procedure : ProcedureBodyNative.declaration (procedures w body p.file) p.file.prefixBytes s.parser p.arguments =
    ProcedureBodyNative.declaration p.procedure p.file.prefixBytes s.parser p.arguments

attribute [local irreducible] NativeInteger.declaration NativeBoolean.run NativeTextObjects.character
  NativeTextObjects.string PhysicalArrayHeaders.object MainDispatch.select

theorem read_eq {lib : PhysicalLibrary} {body : ClosedBody} {p : MainWalk.Program} {s : MainWalk.Cursor}
    (h : Operands lib p.file s.parser s.facts.cells (mainCatalog s.parser p.library))
    (stored : StoredPrefix p.file p.context s.parser s.facts)
    (source : OperandInputs (PhysicalText.objectReaders p.file) p s)
    (routines : RoutineResults lib.toPhysicalWorkers body p s)
    (initials : ArrayBindings.ValidInitials s.parser.arrayNames.values)
    (first : p.file.first ≤ s.parser.position) (bound : s.parser.position ≤ p.file.prefixBytes.length + 1) :
    read lib.toPhysicalWorkers body p.file (Cursor.state s) p.arguments p.library =
      MainPhysical.declaration (PhysicalText.objectReaders p.file) p.function p.procedure
        p.file.prefixBytes (Cursor.state s) p.arguments p.library := by
  let w := lib.toPhysicalWorkers
  let t := p.file.prefixBytes
  let cat := mainCatalog s.parser p.library
  let actual := MainPhysical.calls (objectReaders w s.parser) s.facts.cells
    (functions w body p.file) (procedures w body p.file)
  let original := MainPhysical.calls (PhysicalText.objectReaders p.file) s.facts.cells p.function p.procedure
  obtain ⟨legal, named, metadata, typed⟩ := h.staticDomain
  have arrays : staticArray w t (Cursor.state s) p.arguments cat =
      MainPhysical.array (PhysicalText.objectReaders p.file) t (Cursor.state s) p.arguments cat :=
    (StaticHeaders.arrayObject_eq lib (integer w s.parser) (conditionModel w s.parser)
      legal named metadata initials typed).trans (arrayDeclaration h stored source first bound)
  have arms : Declaration.arm w actual t (Cursor.state s) p.arguments cat =
      MainDispatch.Arm.read original t s.parser p.arguments cat := by
    funext selected
    cases selected with
    | function => exact routines.function
    | procedure => exact routines.procedure
    | arrayType => exact StaticHeaders.arrayType_eq lib legal named metadata
    | subtype => exact StaticHeaders.subtype_eq lib legal named metadata
    | integer =>
      dsimp only [Declaration.arm, MainDispatch.Arm.read, actual, original, MainPhysical.calls, NativeObjects.Readers.calls,
        objectReaders, PhysicalText.objectReaders, CatalogOperands.readers]
      exact (StaticHeaders.integerDeclaration_eq lib (integer w s.parser) legal named metadata).trans
        (integerDeclaration h first bound p.arguments)
    | array => exact congrArg NativeArrayObjects.State.control arrays
    | boolean => exact booleanDeclaration h first bound p.arguments
    | character => exact characterDeclaration h first bound p.arguments
  have fallback : actual.string t s.parser p.arguments cat = original.string t s.parser p.arguments cat :=
    stringDeclaration h first bound p.arguments
  let result (get : MainDispatch.Arm → ParserState) (otherwise : ParserState) (arrayCells : Storage) : State :=
    let chosen := MainDispatch.select get MainDispatch.arms
    let control := match chosen with | some arm => get arm | none => otherwise
    let cells := match chosen with | some .array => arrayCells | _ => s.facts.cells
    ⟨control, if control.position = 0 then NativeArrayObjects.invalid.cells else cells⟩
  change result (Declaration.arm w actual t (Cursor.state s) p.arguments cat) (actual.string t s.parser p.arguments cat)
    (staticArray w t (Cursor.state s) p.arguments cat).cells =
    result (MainDispatch.Arm.read original t s.parser p.arguments cat) (original.string t s.parser p.arguments cat)
      (MainPhysical.array (PhysicalText.objectReaders p.file) t (Cursor.state s) p.arguments cat).cells
  rw [arms, fallback, arrays]

attribute [local irreducible] read MainPhysical.declaration

/-- Replay the full declaration result. The cursor and stores are reconstructed
only after the preceding declaration succeeded. A later failure returns the
same invalid parser and interval pool as the original scanner. -/
theorem scan_eq {lib : PhysicalLibrary} {body : ClosedBody} {p : MainWalk.Program} {args : Inputs} (valid : p.file.Valid)
    (entry : args.Fits p.context)
    (atCursor : ∀ (s : MainWalk.Cursor) {stores : Stores}, SourceFrame p s → Ready p s →
      s.facts.Fits args stores → ArrayBindings.Native.StorageType s.facts.cells →
      Operands lib p.file s.parser s.facts.cells (mainCatalog s.parser p.library) ∧
        OperandInputs (PhysicalText.objectReaders p.file) p s ∧ Callables p s ∧
          RoutineResults lib.toPhysicalWorkers body p s)
    (fuel : Nat) {s : MainWalk.Cursor} {stores : Stores} (frame : SourceFrame p s) (ready : Ready p s)
    (fits : s.facts.Fits args stores) (typed : ArrayBindings.Native.StorageType s.facts.cells) :
    scan lib.toPhysicalWorkers body p.file p.arguments p.library fuel (Cursor.state s) =
      MainPhysical.scan (PhysicalText.objectReaders p.file) p fuel (Cursor.state s) := by
  induction fuel generalizing s stores with
  | zero => simp only [scan, MainPhysical.scan]
  | succ n ih =>
    simp only [scan, MainPhysical.scan]
    by_cases zero : s.parser.position = 0
    · simp only [show (Cursor.state s).control.position = 0 from zero, ↓reduceIte]
    have pos : (Cursor.state s).control.position ≠ 0 := zero
    by_cases done : fixedAfter p.file.prefixBytes (Cursor.state s).control.position "begin" true ≠ 0
    · simp only [ite_eq_right pos, ite_eq_left done]
    simp only [ite_eq_right pos, ite_eq_right done]
    obtain ⟨operands, original, callables, routines⟩ := atCursor s frame ready fits typed
    rw [read_eq operands ready.objects original routines frame.valid.arrays.2.2.1 frame.first frame.valid.1]
    let nextState := MainPhysical.declaration (PhysicalText.objectReaders p.file) p.function p.procedure
      p.file.prefixBytes (Cursor.state s) p.arguments p.library
    change (if nextState.control.position = 0 then NativeArrayObjects.invalid
        else scan lib.toPhysicalWorkers body p.file p.arguments p.library n nextState) =
      (if nextState.control.position = 0 then NativeArrayObjects.invalid
        else MainPhysical.scan (PhysicalText.objectReaders p.file) p n nextState)
    by_cases failed : nextState.control.position = 0
    · simp only [ite_eq_left failed]
    simp only [ite_eq_right failed]
    obtain ⟨next, row, checks, step, same⟩ :=
      MainPhysical.selectedStep original callables ready.objects.scalars.count failed
    have checked := step.checked valid frame.first frame.valid.1 ready entry fits
    obtain ⟨nextStores, _, nextFit⟩ := checked.execution
    rw [show nextState = Cursor.state next from same]
    exact ih (frame.next step ready checked.ready checked.advances checked.bounded) checked.ready nextFit
      (rowCellsTyped checked.rowSource typed checked.ready entry fits)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
