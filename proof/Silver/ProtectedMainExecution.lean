module

public import Silver.ProtectedMainStatements
public import Silver.ScalarInitializerMainDeclarationPath

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions ApplicationPackages ControlBlocks
open ConditionNative.Reached

/-- The current Main executes the identical full source block after its
actual declaration rows, retaining its checks and process effects. -/
structure FullExecuted (w : PhysicalWorkers) (file : OriginalFile) (start : ScanResult)
    (info : PackageBindings.Metadata) (args : Inputs) (before : Stores) (rows : List Declaration)
    (declarationChecks : Option (List Predicate.Check)) (env : Statements.Environment)
    (after : ApplicationScan) (code : Block) (stores : Stores) (result : Statements.Runtime) : Prop where
  original : FullBlockAt w file start info env after code
  initializers : MainDispatch.Discharged declarationChecks
  elaborated : executeDeclarations args before rows = some stores
  checked : ∃ checks, code.check (contextOf start) localLayout (env.functions.bodies (initialState info.stateSchema))
    ((contextOf start).flow (bodyOf start).facts) = some ⟨(contextOf start).flow after.scan.facts, checks⟩ ∧ discharged checks = true
  ran : code.run (contextOf start) env localLayout (mainRuntime args stores) = some result
  fitted : result.Fits (contextOf start) localLayout info.stateSchema ((contextOf start).flow after.scan.facts)
  input : result.input = args.input
  validInput : result.inputValid = args.valid
  rejected : args.valid = false → result.effects.contains .reject = true
  invalidNoOutput : args.valid = false → NoOutput result.effects

private theorem full_invalid_rejected {path : PathFacts.Context} {valid rejected : Bool} {length : Nat}
    (allowed : path.Allows valid length rejected) (complete : completed path = true) (invalid : valid = false) :
    rejected = true := by
  subst valid
  have reachable := allowed.2.1
  exact allowed.2.2 (by simpa only [completed, reachable, Bool.not_true, Bool.false_or] using complete)

theorem AtBegin.runFullBlock {file : OriginalFile} {info : PackageBindings.Metadata} {option : Option Source}
    {raw : Arguments.Runtime.Arguments} {initial before read final rows checks inherited}
    (source : AtBegin (originalMain file info.stateSchema .empty {} option info) (sourceMainInputs info.stateSchema option raw)
      initial before read final rows checks inherited) (schema : info.stateSchema.Valid)
    (library : RoutineLibrary) (libraryTyped : library.environment.Typed info.stateSchema)
    (localOn : library.environment.LocalOn library.effects) (procedures : library.ValidProcedures info.stateSchema)
    (assigned output : Bool) {w after code}
    (block : FullBlockAt w file (bodyEntry file read assigned output) info ⟨final.functions, final.procedures, library⟩ after code)
    (complete : completed after.scan.facts.path = true) (quiet : after.scan.outputOnInvalid = false) :
    let args := sourceMainInputs info.stateSchema option raw
    let start := bodyEntry file read assigned output
    let env : Statements.Environment := ⟨final.functions, final.procedures, library⟩
    ∃ stores result, FullExecuted w file start info args before rows checks env after code stores result := by
  let env : Statements.Environment := ⟨final.functions, final.procedures, library⟩
  obtain ⟨_, declarations, stores, elaborated, fit⟩ := source.enter schema assigned output
  have callable : ProcedureCall.Callable env info.stateSchema :=
    ⟨source.ready.procedures, libraryTyped, localOn.footprints, procedures⟩
  obtain ⟨bodyChecks, result, ran, fitted, progress⟩ := block.execute source.ready.functions callable schema fit
  have path : after.scan.facts.path.Allows result.inputValid result.input.length (result.effects.contains .reject) := fitted.allowed.1
  exact ⟨stores, result, block, declarations, elaborated, bodyChecks, ran, fitted, progress.input, progress.inputValid,
    (fun invalid => full_invalid_rejected path complete (progress.inputValid.trans invalid)),
    fun invalid => progress.extension.from_empty invalid quiet⟩

/-- Declarations, body and checks are selected once before the process input
is supplied. Every invocation runs this same source-selected program. -/
structure FullSelectedBody (w : PhysicalWorkers) (file : OriginalFile) (info : PackageBindings.Metadata)
    (header : MainWalk.Cursor) (arguments : Bool) (before : Stores) (library : RoutineLibrary)
    (start : ScanResult) (after : ApplicationScan) where
  option : Option Source
  final : MainWalk.Cursor
  rows : List Declaration
  initial : List Predicate.Check
  body : List Predicate.Obligation
  code : Block
  declarations : SelectedDeclarations file info.stateSchema .empty {} info header arguments option final rows (some initial)
  original : FullBlockAt w file start info ⟨final.functions, final.procedures, library⟩ after code
  checked : code.check (contextOf start) localLayout (final.functions.bodies (initialState info.stateSchema))
    ((contextOf start).flow (bodyOf start).facts) = some ⟨(contextOf start).flow after.scan.facts, body⟩
  fragment : ∀ check ∈ initial ++ body.map Predicate.Check.path, check.InFragment
  initialFit : ∀ raw, header.facts.Fits (sourceMainInputs info.stateSchema option raw) before
  execute : ∀ raw, ∃ stores result, FullExecuted w file start info (sourceMainInputs info.stateSchema option raw)
    before rows (some initial) ⟨final.functions, final.procedures, library⟩ after code stores result

def FullSelectedBody.checks {w file info header arguments before library start after}
    (selected : FullSelectedBody w file info header arguments before library start after) : List Predicate.Check :=
  selected.initial ++ selected.body.map Predicate.Check.path

noncomputable def FullSelectedBody.run {w file info header arguments before library start after}
    (selected : FullSelectedBody w file info header arguments before library start after)
    (raw : Arguments.Runtime.Arguments) : Option Statements.Runtime := do
  let args := sourceMainInputs info.stateSchema selected.option raw
  let stores ← executeDeclarations args before selected.rows
  selected.code.run (contextOf start) ⟨selected.final.functions, selected.final.procedures, library⟩ localLayout (mainRuntime args stores)

theorem FullSelectedBody.execution {w file info header arguments before library start after}
    (selected : FullSelectedBody w file info header arguments before library start after) (raw : Arguments.Runtime.Arguments) :
    ∃ stores result, selected.run raw = some result ∧
      FullExecuted w file start info (sourceMainInputs info.stateSchema selected.option raw) before selected.rows
        (some selected.initial) ⟨selected.final.functions, selected.final.procedures, library⟩ after selected.code stores result := by
  obtain ⟨stores, result, execution⟩ := selected.execute raw
  refine ⟨stores, result, ?_, execution⟩
  rw [FullSelectedBody.run, execution.elaborated]
  exact execution.ran

theorem FullSelectedBody.invalid_trace {w file info header arguments before library start after}
    (selected : FullSelectedBody w file info header arguments before library start after)
    (shell : arguments = true) {raw result} (invalid : Arguments.Runtime.inputIsValid raw = false)
    (ran : selected.run raw = some result) :
    Sequence.Effect.reject ∈ result.effects ∧ NoOutput result.effects := by
  have chosen := selected.declarations.path.argumentFlag.trans shell
  have input : (sourceMainInputs info.stateSchema selected.option raw).valid = false := by
    cases option : selected.option with
    | none => rw [option] at chosen; contradiction
    | some fallback => exact invalid
  obtain ⟨_, _, reached, executed⟩ := selected.execution raw
  cases Option.some.inj (reached.symm.trans ran)
  exact ⟨List.contains_iff_mem.mp (executed.rejected input), executed.invalidNoOutput input⟩

theorem selectFullBody {file : OriginalFile} {info : PackageBindings.Metadata} {header arguments option final rows checks}
    (selected : SelectedDeclarations file info.stateSchema .empty {} info header arguments option final rows checks)
    {before : Stores} (fits : ∀ raw, header.facts.Fits (sourceMainInputs info.stateSchema option raw) before)
    (physical : PhysicalLibrary) (valid : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (typed : info.Typed) (schema : info.stateSchema.Valid)
    (complete : info.completed ≤ info.routines.length) (writes : ApplicationPackageDeclarations.CompletedFunctionWrites info)
    (earlier : ∀ state ∈ info.states, state.name.first < file.first)
    (library : RoutineLibrary) (members : library.effects = ApplicationPackageCalls.completedEnvironment info)
    (libraryTyped : library.environment.Typed info.stateSchema) (localOn : library.environment.LocalOn library.effects)
    (procedures : library.ValidProcedures info.stateSchema) (slots : PackageNative.ProcedureSlots info library)
    (assigned output : Bool) :
    let read := fromHeader file info.stateSchema .empty {} info arguments (Cursor.state header)
    let start := bodyEntry file read assigned output
    let after := fullMainScan file start info
    after.scan.position ≠ 0 → completed after.scan.facts.path = true → after.scan.outputOnInvalid = false →
    ∃ source : FullSelectedBody physical.toPhysicalWorkers file info header arguments before library start after,
      source.option = option ∧ source.final = final ∧ source.rows = rows ∧ checks = some source.initial := by
  dsimp only
  intro accepted finished quiet
  have first := selected.replay [] (fits [])
  obtain ⟨initial, eq, initialBounded⟩ := first.objects.obligations
  subst checks
  obtain ⟨code, block⟩ := first.fullBlockAt physical valid legal typed complete writes earlier library members localOn slots
    assigned output accepted
  obtain ⟨body, checked, discharged⟩ := block.source.checked block.readers
  have bounded : ∀ check ∈ initial ++ body.map Predicate.Check.path, check.InFragment := by
    intro check member
    rcases List.mem_append.mp member with prior | later
    · exact initialBounded _ prior
    · obtain ⟨obligation, found, rfl⟩ := List.mem_map.mp later
      exact List.all_eq_true.mp discharged obligation found
  refine ⟨⟨option, final, rows, initial, body, code, selected, block, checked, bounded, fits, ?_⟩, rfl, rfl, rfl, rfl⟩
  intro raw
  exact (selected.replay raw (fits raw)).runFullBlock schema library libraryTyped localOn procedures
    assigned output block finished quiet

end Silver.ScalarFunctions.Initializers.MainPhysical
