module

public import Silver.ScalarInitializerClosedFunctionWorkers
public import Silver.ScalarInitializerClosedProcedureWorkers

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainWalk ConditionNative ConditionNative.Reached

/-- A selected local routine retains the actual earlier catalogue and header
cursor that determined its physical workers. This also covers unused routines. -/
inductive RoutineWorkers (w : PhysicalWorkers) (p : MainWalk.Program) : LocalRoutine → Prop
  | ordinary {s : MainWalk.Cursor} {d : Ordinary.LocalFunction} {lengths after} (file : d.file = p.file)
      (source : Ordinary.LocalAt d s.parser p.arguments s.functions (functionHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after) :
      ClosedPhysical.FunctionWorkers w source → RoutineWorkers w p (.ordinary d)
  | procedure {s : MainWalk.Cursor} {d : Ordinary.LocalProcedure} {lengths after} (file : d.file = p.file)
      (source : Ordinary.ProcedureAt d s.parser p.arguments s.functions s.procedures
        (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after) :
      ClosedPhysical.ProcedureWorkers w source → RoutineWorkers w p (.procedure d)
  | expression {s body} (source : ExpressionAt p s body) :
      ExpressionWorkers w p.file s.parser p.arguments body → RoutineWorkers w p (.expression body)

/-- These results are tied to this declaration cursor and its earlier
callables. Each arm refers to the selector and the exact reading it returned. -/
structure CursorWorkers (w : PhysicalWorkers) (p : MainWalk.Program) (s : MainWalk.Cursor) : Prop where
  ordinary : ∀ {d : Ordinary.LocalFunction} {next lengths after}, d.file = p.file → p.choose s = some (.function next) →
    ∀ source : Ordinary.LocalAt d s.parser p.arguments s.functions (functionHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after,
    Ordinary.FunctionObservations d p.function s.parser p.arguments after → ClosedPhysical.FunctionWorkers w source
  procedure : ∀ {d : Ordinary.LocalProcedure} {next lengths after}, d.file = p.file → p.choose s = some (.procedure next) →
    ∀ source : Ordinary.ProcedureAt d s.parser p.arguments s.functions s.procedures
      (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after,
    Ordinary.ProcedureObservations p.procedure d.file.prefixBytes s.parser p.arguments d.locals.control d.bound d.ready after.scan →
      ClosedPhysical.ProcedureWorkers w source
  expression : ∀ {body}, ExpressionAt p s body → ExpressionWorkers w p.file s.parser p.arguments body

private theorem cursorWorkers (physical : PhysicalLibrary) {p : MainWalk.Program} {s}
    (original : p.file.Valid) (legal : Expressions.ValidText p.file.prefixBytes)
    (functions : p.function = functionCalls p.file) (procedures : p.procedure = procedureCalls p.file)
    (first : p.file.first ≤ s.parser.position) (frame : NativeFrame p s) (seed : Ready p s) :
    CursorWorkers physical.toPhysicalWorkers p s := by
  constructor
  · intro d next lengths after unit chosen parsed observed
    obtain ⟨rfl, present⟩ := MainDispatch.choose_source chosen
    have calls : p.function = functionCalls d.file := by rw [unit]; exact functions
    rw [calls] at observed present
    rw [← unit] at present
    exact ClosedPhysical.functionWorkers physical parsed observed (unit ▸ legal) seed.functions frame.functions.locals present
  · intro d next lengths after unit chosen parsed observed
    obtain ⟨rfl, present⟩ := MainDispatch.choose_source chosen
    have calls : p.procedure = procedureCalls d.file := by rw [unit]; exact procedures
    rw [calls] at observed present
    rw [← unit] at present
    exact ClosedPhysical.procedureWorkers physical parsed observed (unit ▸ legal) seed.functions frame.functions.locals present
  · exact fun source => expressionWorkers physical source original legal first frame.functions.locals

private theorem routineStepWorkers {w p s next row checks} {step : Step p s next row checks}
    {routines} (kept : RoutineStep step routines) (current : CursorWorkers w p s) :
    ∀ routine ∈ routines, RoutineWorkers w p routine := by
  intro routine member
  cases kept with
  | object | typeDecl => cases member
  | @ordinary _ d _ _ unit chosen parsed observed =>
    cases List.mem_singleton.mp member
    exact .ordinary (s := s) unit parsed (current.ordinary unit chosen parsed observed)
  | @procedure _ d _ _ unit chosen parsed observed =>
    cases List.mem_singleton.mp member
    exact .procedure (s := s) unit parsed (current.procedure unit chosen parsed observed)
  | @expression body _ source _ =>
    cases List.mem_singleton.mp member
    exact .expression source (current.expression source)

private theorem routineWalkWorkers (physical : PhysicalLibrary) {p : MainWalk.Program} {observed s final rows checks}
    {path : Walk p observed s final rows checks} {routines} (kept : RoutineWalk path routines)
    (original : p.file.Valid) (legal : Expressions.ValidText p.file.prefixBytes)
    (functions : p.function = functionCalls p.file) (procedures : p.procedure = procedureCalls p.file)
    (first : p.file.first ≤ s.parser.position) (bound : s.parser.position ≤ p.file.prefixBytes.length + 1)
    (frame : NativeFrame p s) (seed : Ready p s) {args stores}
    (entry : args.Fits p.context) (fit : s.facts.Fits args stores) :
    Walk p (fun s => observed s ∧ CursorWorkers physical.toPhysicalWorkers p s) s final rows checks ∧
      ∀ routine ∈ routines, RoutineWorkers physical.toPhysicalWorkers p routine := by
  induction kept generalizing stores with
  | @done s pos began => exact ⟨.done s pos began, by simp⟩
  | @next s mid final row rows hc tc positive before seen step walk head tail one two ih =>
    have current := cursorWorkers physical original legal functions procedures first frame seed
    have checked := step.checked original first bound seed entry fit
    obtain ⟨next, _, fits⟩ := checked.execution
    obtain ⟨rest, nested⟩ := ih (Nat.le_trans first (Nat.le_of_lt checked.advances)) checked.bounded
      (frame.next step seed checked.ready checked.bounded) checked.ready fits
    exact ⟨.next positive before ⟨seen, current⟩ step rest,
      fun routine member => (List.mem_append.mp member).elim (routineStepWorkers one current routine) (nested routine)⟩

abbrev OriginalRoutineWalk (w : PhysicalWorkers) (p : MainWalk.Program) :=
  Walk p (fun s => OperandInputs (PhysicalText.objectReaders p.file) p s ∧ CursorWorkers w p s)

/-- The optional argument advances to the source-selected parser before
the local declaration walk; both variants retain every original operand observation. -/
inductive HeaderRoutineCursors (w : PhysicalWorkers) {file schema globals bits library header} :
    {arguments : Bool} → {option : Option Source} → {final : MainWalk.Cursor} → {rows : List Declaration} →
      {checks : Option (List Predicate.Check)} → DeclarationPath file schema globals bits library header arguments option final rows checks → Prop
  | direct {final rows checks} {scan : ScannedDeclarations (originalMain file schema globals bits none library) header final rows checks} :
      OriginalRoutineWalk w (originalMain file schema globals bits none library) header final rows checks →
        HeaderRoutineCursors w (DeclarationPath.direct scan)
  | argument {fallback after final rows checks} {read : readArgument file.prefixBytes header.parser = some (fallback, after)}
      {scan : let p := originalMain file schema globals bits (some fallback) library
        ScannedDeclarations p (argumentCursor p header after) final rows checks} :
      OriginalRoutineWalk w (originalMain file schema globals bits (some fallback) library)
        (argumentCursor (originalMain file schema globals bits (some fallback) library) header after) final rows checks →
        HeaderRoutineCursors w (DeclarationPath.argument read scan)

theorem DeclarationPath.routineWalk {file schema globals bits library header arguments option final rows checks routines}
    {path : DeclarationPath file schema globals bits library header arguments option final rows checks}
    (source : HeaderRoutines path routines) (physical : PhysicalLibrary) (original : file.Valid)
    (legal : Expressions.ValidText file.prefixBytes) : HeaderRoutineCursors physical.toPhysicalWorkers path ∧
      ∀ routine ∈ routines, RoutineWorkers physical.toPhysicalWorkers (originalMain file schema globals bits option library) routine := by
  cases source with
  | @direct _ _ _ _ scan walk =>
    obtain ⟨args, stores, entry, fit⟩ := scan.initialStores
    obtain ⟨sites, routines⟩ := routineWalkWorkers physical walk original legal rfl rfl scan.first scan.bounded scan.initialFrame.toNativeFrame scan.ready entry fit
    exact ⟨.direct (scan := scan) sites, routines⟩
  | @argument _ _ _ _ _ _ read scan walk =>
    obtain ⟨args, stores, entry, fit⟩ := scan.initialStores
    obtain ⟨sites, routines⟩ := routineWalkWorkers physical walk original legal rfl rfl scan.first scan.bounded scan.initialFrame.toNativeFrame scan.ready entry fit
    exact ⟨.argument (read := read) (scan := scan) sites, routines⟩

theorem DeclarationPath.routineWorkers {file schema globals bits library header arguments option final rows checks routines}
    {path : DeclarationPath file schema globals bits library header arguments option final rows checks}
    (source : HeaderRoutines path routines) (physical : PhysicalLibrary) (original : file.Valid)
    (legal : Expressions.ValidText file.prefixBytes) : ∀ routine ∈ routines,
      RoutineWorkers physical.toPhysicalWorkers (originalMain file schema globals bits option library) routine :=
  (DeclarationPath.routineWalk source physical original legal).2

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
