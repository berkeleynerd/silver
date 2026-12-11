module

public import Silver.ScalarInitializerMainSourceFrame
public import Silver.ApplicationPackageMainEntryCursors

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence Occurrence.Mixed MainWalk ExpressionFunctions

noncomputable abbrev originalMain (file : OriginalFile) (schema : Packages.StateSchema)
    (globals : Integer.Analysis) (bits : Boolean.Analysis) (option : Option Source) (library : PackageBindings.Metadata) :=
  PhysicalText.mainProgram (sourceProgram file schema globals bits option library)

/-- Each successful declaration consumes at least one source position. Use
the remaining source window for the physical Read_Declarations traversal. -/
noncomputable def declarations (p : MainWalk.Program) (input : State) : State :=
  scan (PhysicalText.objectReaders p.file) p (remainingAt p.file.prefixBytes input.control.position + 1) input

private theorem retainedRoutines {p : MainWalk.Program} {s next row checks} (step : Step p s next row checks) :
    next.functions.routines = s.functions.routines := by cases step <;> rfl

private theorem packageRoutines {p : MainWalk.Program} {observed s final rows checks}
    (path : Walk p observed s final rows checks) : final.functions.routines = s.functions.routines := by
  induction path with
  | done => rfl
  | next _ _ _ step _ rest => exact rest.trans (retainedRoutines step)

/-- The physical scanner returns the same parser and interval cells that
supply the declaration checks, runtime stores and callable environment at begin. -/
structure AtBegin (p : MainWalk.Program) (args : Inputs) (initial : Facts) (stores : Stores) (result : State)
    (final : MainWalk.Cursor) (rows : List Declaration) (checks : Option (List Predicate.Check))
    (packageRoutines : List (Option PackageFunction)) : Prop where
  physical : Cursor.state final = result
  frame : SourceFrame p final
  ready : Ready p final
  routines : final.functions.routines = packageRoutines
  objects : ObjectElaboration p.file p.context initial args stores ⟨final.parser, final.facts, rows⟩ checks

private theorem physicalReaders {q : MainWalk.Program} (valid : q.file.Valid)
    (routines : RoutineReaders q (NativeFrame (PhysicalText.mainProgram q))) (s : MainWalk.Cursor)
    (start : q.file.first ≤ s.parser.position) (last : s.parser.position ≤ q.file.prefixBytes.length + 1)
    (ready : Ready (PhysicalText.mainProgram q) s) (prior : SourceFrame (PhysicalText.mainProgram q) s) :
    OperandInputs (PhysicalText.objectReaders q.file) (PhysicalText.mainProgram q) s ∧
      Callables (PhysicalText.mainProgram q) s :=
  ⟨PhysicalText.mainOperands (p := q) (s := s) valid ready.objects
      (MainCatalog.At.matched (p := q) (s := s) prior.functions) start last,
    routines s start last ready prior.toNativeFrame⟩

/-- The successful physical declaration scanner retains its source walk,
native output and final parser frame independently of the process arguments. -/
structure ScannedDeclarations (p : MainWalk.Program) (start final : MainWalk.Cursor)
    (rows : List Declaration) (checks : Option (List Predicate.Check)) : Prop where
  path : Walk p (OperandInputs (PhysicalText.objectReaders p.file) p) start final rows checks
  physical : Cursor.state final = declarations p (Cursor.state start)
  frame : SourceFrame p final
  ready : Ready p start
  first : p.file.first ≤ start.parser.position
  bounded : start.parser.position ≤ p.file.prefixBytes.length + 1
  initialFrame : SourceFrame p start
  initialStores : ∃ args stores, args.Fits p.context ∧ start.facts.Fits args stores

theorem ScannedDeclarations.elaboration {p start final rows checks} {args : Inputs} {stores : Stores}
    (scanned : ScannedDeclarations p start final rows checks) (valid : p.file.Valid)
    (entry : args.Fits p.context) (ready : Ready p start) (fit : start.facts.Fits args stores)
    (frame : SourceFrame p start) :
    AtBegin p args start.facts stores (declarations p (Cursor.state start)) final rows checks start.functions.routines ∧
      ∀ d ∈ rows, d.site.unit = p.file.kind ∧ start.parser.position - (p.file.first - 1) ≤ d.site.span.first := by
  obtain ⟨done, objects, positions⟩ := scanned.path.elaboration valid frame.first frame.valid.1 ready entry fit
  exact ⟨⟨scanned.physical, scanned.frame, done, packageRoutines scanned.path, objects⟩, positions⟩

theorem sourceScan {file : OriginalFile} {schema globals bits option library} (valid : file.Valid)
    (schemaValid : schema.Valid) (raw : Arguments.Runtime.Arguments) {s : MainWalk.Cursor} {stores : Stores}
    (ready : Ready (originalMain file schema globals bits option library) s)
    (frame : SourceFrame (originalMain file schema globals bits option library) s)
    (fit : s.facts.Fits (sourceMainInputs schema option raw) stores)
    (success : (declarations (originalMain file schema globals bits option library) (Cursor.state s)).control.position ≠ 0) :
    ∃ final rows checks, ScannedDeclarations (originalMain file schema globals bits option library) s final rows checks := by
  let p := originalMain file schema globals bits option library
  have read := physicalReaders (q := sourceProgram file schema globals bits option library) valid
    (sourceReaders valid schema globals bits option library)
  obtain ⟨final, rows, checks, path, physical, finished⟩ := recoverWithProgress (p := p) (s := s)
    (r := PhysicalText.objectReaders file) (invariant := SourceFrame p) valid
    (sourceMainInputs_fit schemaValid globals bits option raw) read
    (fun step before after advance bound prior => prior.next step before after advance bound)
    (remainingAt file.prefixBytes s.parser.position + 1) frame.first frame.valid.1 ready fit frame success
  exact ⟨final, rows, checks, path, physical, finished, ready, frame.first, frame.valid.1, frame,
    _, _, sourceMainInputs_fit schemaValid globals bits option raw, fit⟩

theorem sourceElaboration {file : OriginalFile} {schema globals bits option library} (valid : file.Valid)
    (schemaValid : schema.Valid) (raw : Arguments.Runtime.Arguments) {s : MainWalk.Cursor} {stores : Stores}
    (ready : Ready (originalMain file schema globals bits option library) s)
    (frame : SourceFrame (originalMain file schema globals bits option library) s)
    (fit : s.facts.Fits (sourceMainInputs schema option raw) stores)
    (success : (declarations (originalMain file schema globals bits option library) (Cursor.state s)).control.position ≠ 0) :
    let p := originalMain file schema globals bits option library
    ∃ final rows checks, AtBegin p (sourceMainInputs schema option raw) s.facts stores (declarations p (Cursor.state s)) final rows checks s.functions.routines ∧
      ∀ d ∈ rows, d.site.unit = file.kind ∧ s.parser.position - (file.first - 1) ≤ d.site.span.first := by
  obtain ⟨final, rows, checks, scanned⟩ := sourceScan valid schemaValid raw ready frame fit success
  exact ⟨final, rows, checks, scanned.elaboration valid (sourceMainInputs_fit schemaValid globals bits option raw)
    ready fit frame⟩

theorem AtBegin.execution {file schema globals bits option library initial start result final rows checks inherited}
    {raw : Arguments.Runtime.Arguments} (valid : schema.Valid)
    (atBegin : AtBegin (originalMain file schema globals bits option library) (sourceMainInputs schema option raw)
      initial start result final rows checks inherited) :
    MainDispatch.Discharged checks ∧ ∃ stores, executeDeclarations (sourceMainInputs schema option raw) start rows = some stores ∧
      (mainRuntime (sourceMainInputs schema option raw) stores).Fits (contextOf ⟨final.parser, false, false⟩) localLayout schema
        ((contextOf ⟨final.parser, false, false⟩).flow (bodyOf ⟨final.parser, false, false⟩).facts) :=
  ⟨atBegin.objects.obligations, atBegin.objects.mainInvocation valid⟩

theorem afterArgumentFrame {p : MainWalk.Program} {s : MainWalk.Cursor} {cursor fallback nextFacts}
    (textValid : Expressions.ValidText p.file.prefixBytes) (prior : SourceFrame p s)
    (source : ArgumentAt p.file.prefixBytes s.parser fallback cursor) :
    SourceFrame p {s with parser := cursor, facts := nextFacts} := by
  have checked := Expressions.model_argument_valid _ textValid _ prior.valid
  rw [argument_complete source] at checked
  refine ⟨⟨checked, ?_, ?_⟩, Nat.le_trans prior.first (Nat.le_of_lt (ApplicationPackageMain.argument_after prior.valid.1 source)), ?_⟩
  · cases source
    exact prior.functions.noncallable ⟨rfl, rfl, [], (List.append_nil _).symm⟩
  · cases source
    exact ⟨prior.procedures.signatures, prior.procedures.summaries⟩
  · cases source
    exact prior.origins

/-- The argument row uses the value selected from this actual process
invocation. Main's cases then share one source-ordered declaration scanner. -/
theorem sourceWithArgument {file : OriginalFile} {schema globals bits library} (valid : file.Valid)
    (textValid : Expressions.ValidText file.prefixBytes) (schemaValid : schema.Valid) (raw : Arguments.Runtime.Arguments)
    {s : MainWalk.Cursor} {cursor fallback stores}
    (stored : StoredPrefix file (mainContext schema globals bits false) s.parser s.facts)
    (safe : s.functions.Valid schema) (previous : s.procedures.Valid)
    (frame : SourceFrame (originalMain file schema globals bits (some fallback) library) s)
    (fit : s.facts.Fits (sourceMainInputs schema (some fallback) raw) stores)
    (argument : readArgument file.prefixBytes s.parser = some (fallback, cursor))
    (success : let p := originalMain file schema globals bits (some fallback) library
      let facts := (argumentRow file s.parser cursor).next p.context s.facts ()
      (declarations p ⟨cursor, facts.cells⟩).control.position ≠ 0) :
    let p := originalMain file schema globals bits (some fallback) library
    let arg := argumentRow file s.parser cursor
    let facts := arg.next p.context s.facts ()
    ∃ final rows checks, AtBegin p (sourceMainInputs schema (some fallback) raw) s.facts stores
      (declarations p ⟨cursor, facts.cells⟩) final (arg :: rows)
      (appendChecks (some ((arg.initializerChecks p.context s.facts).map .path)) checks) s.functions.routines := by
  let p := originalMain file schema globals bits (some fallback) library
  let d := argumentRow file s.parser cursor
  let next : MainWalk.Cursor := {s with parser := cursor, facts := d.next p.context s.facts ()}
  have arg := argument_source_row (file := file) (ctx := p.context) rfl stored.texts.names argument
  have entry := sourceMainInputs_fit schemaValid globals bits (some fallback) raw
  have prefixRows := arg.storedPrefix stored.scalars stored.bits stored.arrays stored.texts.metadata stored.subtypes rfl rfl stored.reader.scalars
  have ready : Ready p next := ⟨prefixRows, safe, previous⟩
  obtain ⟨_, _, _, nextFit, _, _⟩ := Declaration.execute entry fit arg.form arg.admitted
  obtain ⟨final, rows, checks, endFrame, locations⟩ := sourceElaboration (s := next) valid schemaValid raw ready
    (afterArgumentFrame textValid frame arg.source) nextFit success
  exact ⟨final, rows, checks, endFrame.physical, endFrame.frame, endFrame.ready, endFrame.routines, prependArgument arg entry fit endFrame.objects locations⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
