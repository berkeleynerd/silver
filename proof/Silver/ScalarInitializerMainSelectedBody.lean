module

public import Silver.ScalarInitializerMainDeclarationPath
public import Silver.ScalarInitializerMainObligations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions ApplicationPackages ControlBlocks

/-- Main's declaration path, local callables, decoded body and two ordered
check lists are chosen once at their original source cursors. Each argument
vector executes those same declarations and statements. -/
structure SelectedBody (file : OriginalFile) (info : PackageBindings.Metadata) (header : MainWalk.Cursor)
    (arguments : Bool) (before : Stores) (library : RoutineLibrary) (start : ScanResult) (after : ApplicationScan)
    (kind : BodyKind := .ofFile file) where
  option : Option Source
  final : MainWalk.Cursor
  rows : List Declaration
  initial : List Predicate.Check
  body : List Predicate.Obligation
  code : Block
  declarations : SelectedDeclarations file info.stateSchema .empty {} info header arguments option final rows (some initial)
  original : BlockAt file start info ⟨final.functions, final.procedures, library⟩ after code kind
  checked : code.check (contextOf start) localLayout (final.functions.bodies (initialState info.stateSchema))
    ((contextOf start).flow (bodyOf start).facts) = some ⟨(contextOf start).flow after.scan.facts, body⟩
  fragment : ∀ check ∈ initial ++ body.map Predicate.Check.path, check.InFragment
  initialFit : ∀ raw, header.facts.Fits (sourceMainInputs info.stateSchema option raw) before
  execute : ∀ raw, ∃ stores result, Executed file start info (sourceMainInputs info.stateSchema option raw)
    before rows (some initial) ⟨final.functions, final.procedures, library⟩ after code stores result kind

def SelectedBody.checks {file info header arguments before library start after kind}
    (selected : SelectedBody file info header arguments before library start after kind) : List Predicate.Check :=
  selected.initial ++ selected.body.map Predicate.Check.path

/-- Evaluate this reading by running its declaration rows, then its block.
The result carries the ordered effects for the enclosing process runtime. -/
noncomputable def SelectedBody.run {file info header arguments before library start after kind}
    (selected : SelectedBody file info header arguments before library start after kind) (raw : Arguments.Runtime.Arguments) :
    Option Statements.Runtime := do
  let args := sourceMainInputs info.stateSchema selected.option raw
  let stores ← executeDeclarations args before selected.rows
  selected.code.run (contextOf start) ⟨selected.final.functions, selected.final.procedures, library⟩ localLayout (mainRuntime args stores)

theorem SelectedBody.execution {file info header arguments before library start after kind}
    (selected : SelectedBody file info header arguments before library start after kind) (raw : Arguments.Runtime.Arguments) :
    ∃ stores result, selected.run raw = some result ∧
      Executed file start info (sourceMainInputs info.stateSchema selected.option raw) before selected.rows
        (some selected.initial) ⟨selected.final.functions, selected.final.procedures, library⟩ after selected.code stores result kind := by
  obtain ⟨stores, result, execution⟩ := selected.execute raw
  refine ⟨stores, result, ?_, execution⟩
  rw [SelectedBody.run, execution.elaborated]
  exact execution.ran

/-- The argument declaration reads this invocation's validity. On invalid
input its actual execution reaches Reject and performs no output operation. -/
theorem SelectedBody.invalid_trace {file info header arguments before library start after kind}
    (selected : SelectedBody file info header arguments before library start after kind)
    (shell : arguments = true) {raw result} (invalid : Arguments.Runtime.inputIsValid raw = false)
    (ran : selected.run raw = some result) :
    Sequence.Effect.reject ∈ result.effects ∧ NoOutput result.effects := by
  have chosen := selected.declarations.path.argumentFlag.trans shell
  have input : (sourceMainInputs info.stateSchema selected.option raw).valid = false := by
    cases option : selected.option with
    | none =>
      rw [option] at chosen
      contradiction
    | some fallback => exact invalid
  obtain ⟨_, _, reached, executed⟩ := selected.execution raw
  cases Option.some.inj (reached.symm.trans ran)
  exact ⟨List.contains_iff_mem.mp (executed.rejected input), executed.invalidNoOutput input⟩

theorem selectBody {file : OriginalFile} {info : PackageBindings.Metadata} {header arguments option final rows checks}
    (selected : SelectedDeclarations file info.stateSchema .empty {} info header arguments option final rows checks)
    {before : Stores} (fits : ∀ raw, header.facts.Fits (sourceMainInputs info.stateSchema option raw) before)
    (valid : file.Valid) (typed : info.Typed) (schema : info.stateSchema.Valid)
    (earlier : ∀ state ∈ info.states, state.name.first < file.first)
    (library : RoutineLibrary) (members : library.effects = ApplicationPackageCalls.completedEnvironment info)
    (libraryTyped : library.environment.Typed info.stateSchema) (localOn : library.environment.LocalOn library.effects)
    (procedures : library.ValidProcedures info.stateSchema) (slots : ExpressionFunctions.PackageNative.ProcedureSlots info library)
    (kind : BodyKind) (assigned output : Bool) :
    let read := fromHeader file info.stateSchema .empty {} info arguments (Cursor.state header)
    let start := bodyEntry file read assigned output
    let after := mainScan file kind start info
    after.scan.position ≠ 0 → completed after.scan.facts.path = true → after.scan.outputOnInvalid = false →
    ∃ source : SelectedBody file info header arguments before library start after kind,
      source.option = option ∧ source.final = final ∧ source.rows = rows ∧ checks = some source.initial := by
  dsimp only
  intro accepted complete quiet
  have first := selected.replay [] (fits [])
  obtain ⟨initial, eq, initialBounded⟩ := first.objects.obligations
  subst checks
  obtain ⟨code, block⟩ := first.blockAt valid typed earlier library members localOn slots kind assigned output accepted
  obtain ⟨body, checked, discharged⟩ := block.source.checked block.readers
  have bounded : ∀ check ∈ initial ++ body.map Predicate.Check.path, check.InFragment := by
    intro check member
    rcases List.mem_append.mp member with prior | later
    · exact initialBounded _ prior
    · obtain ⟨obligation, found, rfl⟩ := List.mem_map.mp later
      exact List.all_eq_true.mp discharged obligation found
  refine ⟨⟨option, final, rows, initial, body, code, selected, block, checked, bounded, fits, ?_⟩, rfl, rfl, rfl, rfl⟩
  intro raw
  exact (selected.replay raw (fits raw)).runBlock schema library libraryTyped localOn procedures assigned output block complete quiet

end Silver.ScalarFunctions.Initializers.MainPhysical
