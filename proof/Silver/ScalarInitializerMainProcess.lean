module

public import Silver.ScalarInitializerMainExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Occurrence Occurrence.Mixed Predicate Compose MainWalk ExpressionFunctions

private theorem argumentCatalog {file : OriginalFile} {library header cursor fallback functions}
    (initial : MainCatalog.At file.prefixBytes library header functions) (parsed : ArgumentAt file.prefixBytes header fallback cursor) :
    MainCatalog.At file.prefixBytes library cursor functions := by
  cases parsed
  exact initial.noncallable ⟨rfl, rfl, [], (List.append_nil _).symm⟩

/-- When the process argument is present, execute its original declaration
before reading Main's remaining declarations. Its selected source bytes are
available to every later initializer and to the final invocation. -/
theorem withArgument {file : OriginalFile} {schema : Packages.StateSchema} (globals : Integer.Analysis) (bits : Boolean.Analysis)
    {library calls header cursor fallback} {initial : Facts} {stores : Stores} {functions : Prefix} {procedures : ScalarProcedures.Environment}
    (valid : file.Valid) (schemaValid : schema.Valid) (raw : Arguments.Runtime.Arguments)
    (earlier : functions.Valid schema) (previous : procedures.Valid)
    (stored : StoredPrefix file (mainContext schema globals bits false) header initial)
    (fit : initial.Fits (sourceMainInputs schema (some fallback) raw) stores)
    (catalog : MainCatalog.At file.prefixBytes library header functions)
    (parsed : readArgument file.prefixBytes header = some (fallback, cursor)) (started : file.first ≤ cursor.position)
    (routines : RoutineReaders (MainWalk.mainProgram file schema globals bits (some fallback) library calls)) (fuel : Nat)
    (success : let p := PhysicalText.mainProgram (MainWalk.mainProgram file schema globals bits (some fallback) library calls)
      let facts := (argumentRow file header cursor).next p.context initial ()
      (scan (PhysicalText.objectReaders file) p fuel ⟨cursor, facts.cells⟩).control.position ≠ 0) :
    let p := PhysicalText.mainProgram (MainWalk.mainProgram file schema globals bits (some fallback) library calls)
    let d := argumentRow file header cursor
    let facts := d.next p.context initial ()
    ∃ final rows checks, Cursor.state final = scan (PhysicalText.objectReaders file) p fuel ⟨cursor, facts.cells⟩ ∧
      MainCatalog.At file.prefixBytes library final.parser final.functions ∧ Ready p final ∧
      ObjectElaboration file p.context initial (sourceMainInputs schema (some fallback) raw) stores
        ⟨final.parser, final.facts, d :: rows⟩ (appendChecks (some ((d.initializerChecks p.context initial).map .path)) checks) := by
  let p := MainWalk.mainProgram file schema globals bits (some fallback) library calls
  let d := argumentRow file header cursor
  let s : MainWalk.Cursor := ⟨cursor, d.next p.context initial (), functions, procedures⟩
  have arg := argument_source_row (file := file) (ctx := p.context) rfl stored.texts.names parsed
  have entry := sourceMainInputs_fit schemaValid globals bits (some fallback) raw
  have next := arg.storedPrefix stored.scalars stored.bits stored.arrays stored.texts.metadata stored.subtypes rfl rfl stored.reader.scalars
  have ready : Ready (PhysicalText.mainProgram p) s := ⟨next, earlier, previous⟩
  obtain ⟨_, _, _, nextFit, _, _⟩ := Declaration.execute entry fit arg.form arg.admitted
  obtain ⟨final, rows, checks, physical, completed, done, body, locations⟩ := elaboration (p := p) (s := s) valid entry routines fuel
    started (argumentFollowing_bound arg.source) ready nextFit (argumentCatalog catalog arg.source) success
  exact ⟨final, rows, checks, physical, completed, done, prependArgument arg entry fit body locations⟩

/-- The plain single-file entry has no earlier package or local declarations
and starts with the native initial object stores and callable tables. -/
theorem single (bytes : Source) (calls : MainDispatch.Calls) (raw : Arguments.Runtime.Arguments) (position contextFirst fuel : Nat)
    (first : 1 ≤ position) (bound : position ≤ bytes.length + 1)
    (routines : RoutineReaders (MainWalk.mainProgram (.single bytes) [] .empty {} none {} calls))
    (success : let p := PhysicalText.mainProgram (MainWalk.mainProgram (.single bytes) [] .empty {} none {} calls)
      (scan (PhysicalText.objectReaders (.single bytes)) p fuel (Cursor.state (singleStart position contextFirst))).control.position ≠ 0) :
    let p := PhysicalText.mainProgram (MainWalk.mainProgram (.single bytes) [] .empty {} none {} calls)
    let s := singleStart position contextFirst
    let args := sourceMainInputs [] none raw
    ∃ final rows checks, Cursor.state final = scan (PhysicalText.objectReaders (.single bytes)) p fuel (Cursor.state s) ∧
      MainCatalog.At bytes {} final.parser final.functions ∧ Ready p final ∧ MainDispatch.Discharged checks ∧
      ∃ reached, executeDeclarations args (freshStores emptyFrame) rows = some reached ∧
        (mainRuntime args reached).Fits (contextOf ⟨final.parser, false, false⟩) localLayout []
          ((contextOf ⟨final.parser, false, false⟩).flow (bodyOf ⟨final.parser, false, false⟩).facts) := by
  let s := singleStart position contextFirst
  have seed := single_ready bytes calls position contextFirst
  have known : MainCatalog.At bytes {} s.parser s.functions := MainCatalog.entry bytes rfl rfl rfl
    (Prefix.empty_packageSlots _) rfl (Nat.zero_le _)
  have schema : Packages.StateSchema.Valid [] := ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  exact invocation (file := .single bytes) (s := s) True.intro schema routines fuel first bound
    ⟨seed.objects, seed.functions, seed.procedures⟩ (emptyFacts_fits (sourceMainInputs [] none raw)) known success

end Silver.ScalarFunctions.Initializers.MainPhysical
