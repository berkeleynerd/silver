module

public import Silver.ScalarInitializerMainFromHeader

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed MainWalk

def argumentCursor (p : MainWalk.Program) (header : MainWalk.Cursor) (after : ParserState) : MainWalk.Cursor :=
  {header with parser := after, facts := (argumentRow p.file header.parser after).next p.context header.facts ()}

/-- The argument form first reads and installs the declaration at the
original header. The remaining rows and their checks start at its returned
cursor. Both forms retain every local routine step in the physical walk. -/
inductive DeclarationPath (file : OriginalFile) (schema : Packages.StateSchema) (globals : Integer.Analysis)
    (bits : Boolean.Analysis) (library : PackageBindings.Metadata) (header : MainWalk.Cursor) :
    Bool → Option Source → MainWalk.Cursor → List Declaration → Option (List Predicate.Check) → Prop
  | direct {final rows checks}
      (scan : ScannedDeclarations (originalMain file schema globals bits none library) header final rows checks) :
      DeclarationPath file schema globals bits library header false none final rows checks
  | argument {fallback cursor final rows checks}
      (read : readArgument file.prefixBytes header.parser = some (fallback, cursor))
      (scan : let p := originalMain file schema globals bits (some fallback) library
        ScannedDeclarations p (argumentCursor p header cursor) final rows checks) :
      DeclarationPath file schema globals bits library header true (some fallback) final
        (argumentRow file header.parser cursor :: rows)
        (appendChecks (some (((argumentRow file header.parser cursor).initializerChecks
          (mainContext schema globals bits true) header.facts).map .path)) checks)

theorem DeclarationPath.chosen {file schema globals bits library header arguments option final rows checks}
    (path : DeclarationPath file schema globals bits library header arguments option final rows checks) :
    ChosenArgument file.prefixBytes header.parser arguments option := by
  cases path with
  | direct => rfl
  | argument read _ => exact ⟨_, read⟩

theorem DeclarationPath.argumentFlag {file schema globals bits library header arguments option final rows checks}
    (path : DeclarationPath file schema globals bits library header arguments option final rows checks) :
    option.isSome = arguments := by
  cases path <;> rfl

/-- The same source path elaborates in every fitting starting store,
including arbitrary backing values in the header's unallocated text slots. -/
structure SelectedDeclarations (file : OriginalFile) (schema : Packages.StateSchema) (globals : Integer.Analysis)
    (bits : Boolean.Analysis) (library : PackageBindings.Metadata) (header : MainWalk.Cursor)
    (arguments : Bool) (option : Option Source) (final : MainWalk.Cursor) (rows : List Declaration)
    (checks : Option (List Predicate.Check)) : Prop where
  path : DeclarationPath file schema globals bits library header arguments option final rows checks
  replay : ∀ (raw : Arguments.Runtime.Arguments) {before : Stores},
    header.facts.Fits (sourceMainInputs schema option raw) before →
    AtBegin (originalMain file schema globals bits option library) (sourceMainInputs schema option raw)
      header.facts before (fromHeader file schema globals bits library arguments (Cursor.state header))
      final rows checks header.functions.routines

attribute [local irreducible] declarations readArgument

/-- Recover the scanner path once. The progress argument requires an
inhabited initial frame. Replaying the recovered path handles every actual
argument vector and starting store using its own concrete declaration reads. -/
theorem selectHeader {file : OriginalFile} {schema globals bits library} (valid : file.Valid)
    (textValid : Expressions.ValidText file.prefixBytes) (schemaValid : schema.Valid)
    {s : MainWalk.Cursor} {witness : Stores} (arguments : Bool)
    (stored : StoredPrefix file (mainContext schema globals bits false) s.parser s.facts)
    (safe : s.functions.Valid schema) (previous : s.procedures.Valid)
    (frame : ∀ option, SourceFrame (originalMain file schema globals bits option library) s)
    (inhabited : ∀ option, s.facts.Fits (sourceMainInputs schema option []) witness)
    (accepted : (fromHeader file schema globals bits library arguments (Cursor.state s)).control.position ≠ 0) :
    ∃ option final rows checks, SelectedDeclarations file schema globals bits library s arguments option final rows checks := by
  have positive : s.parser.position ≠ 0 := headerPresent accepted
  cases arguments with
  | false =>
    let p := originalMain file schema globals bits none library
    have result : fromHeader file schema globals bits library false (Cursor.state s) = declarations p (Cursor.state s) :=
      ite_eq_right positive
    have ready : Ready p s := ⟨stored, safe, previous⟩
    obtain ⟨final, rows, checks, scan⟩ := sourceScan (s := s) valid schemaValid [] ready (frame none)
      (inhabited none) (result ▸ accepted)
    refine ⟨none, final, rows, checks, .direct scan, ?_⟩
    intro raw before fit
    rw [result]
    exact (scan.elaboration valid (sourceMainInputs_fit schemaValid globals bits none raw) ready fit (frame none)).1
  | true =>
    cases parsed : readArgument file.prefixBytes s.parser with
    | none =>
      have failed : fromHeader file schema globals bits library true (Cursor.state s) = NativeArrayObjects.invalid := by
        simp only [fromHeader, ite_eq_right positive, ↓reduceIte, Cursor.state, parsed]
      exact False.elim (accepted (congrArg (fun k : State => k.control.position) failed))
    | some pair =>
      obtain ⟨fallback, cursor⟩ := pair
      let p := originalMain file schema globals bits (some fallback) library
      let next := argumentCursor p s cursor
      have result : fromHeader file schema globals bits library true (Cursor.state s) = declarations p (Cursor.state next) := by
        change _ = declarations p ⟨cursor, s.facts.cells⟩
        simp only [fromHeader, ite_eq_right positive, ↓reduceIte, Cursor.state, parsed, p]
      have arg := argument_source_row (file := file) (ctx := p.context) rfl stored.texts.names parsed
      have prefixRows := arg.storedPrefix stored.scalars stored.bits stored.arrays stored.texts.metadata
        stored.subtypes rfl rfl stored.reader.scalars
      have ready : Ready p next := ⟨prefixRows, safe, previous⟩
      have frameNext : SourceFrame p next := afterArgumentFrame textValid (frame (some fallback)) arg.source
      have nextFits (raw : Arguments.Runtime.Arguments) {before : Stores}
          (fit : s.facts.Fits (sourceMainInputs schema (some fallback) raw) before) :
          ∃ after, next.facts.Fits (sourceMainInputs schema (some fallback) raw) after := by
        obtain ⟨_, _, _, nextFit, _, _⟩ := Declaration.execute
          (sourceMainInputs_fit schemaValid globals bits (some fallback) raw) fit arg.form arg.admitted
        exact ⟨_, nextFit⟩
      obtain ⟨_, seed⟩ := nextFits [] (inhabited (some fallback))
      obtain ⟨final, rows, checks, scan⟩ := sourceScan (s := next) valid schemaValid [] ready frameNext seed (result ▸ accepted)
      refine ⟨some fallback, final, _, _, .argument parsed scan, ?_⟩
      intro raw before fit
      have entry := sourceMainInputs_fit schemaValid globals bits (some fallback) raw
      obtain ⟨_, fitting⟩ := nextFits raw fit
      obtain ⟨tail, locations⟩ := scan.elaboration valid entry ready fitting frameNext
      rw [result]
      exact ⟨tail.physical, tail.frame, tail.ready, tail.routines, prependArgument arg entry fit tail.objects locations⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
