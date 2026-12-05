module

public import Silver.ScalarInitializerMainStatements

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions ApplicationPackages ControlBlocks

/-- One Main invocation retains its declaration order, executed object stores,
all body checks, and the runtime output of the same decoded statement block. -/
structure Executed (file : OriginalFile) (start : ScanResult) (info : PackageBindings.Metadata) (args : Inputs)
    (before : Stores) (rows : List Declaration) (declarationChecks : Option (List Predicate.Check))
    (env : Statements.Environment) (after : ApplicationScan) (code : Block) (stores : Stores) (result : Statements.Runtime)
    (kind : BodyKind := .ofFile file) : Prop where
  original : BlockAt file start info env after code kind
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

private theorem invalidRejected {path : PathFacts.Context} {valid rejected : Bool} {length : Nat}
    (allowed : path.Allows valid length rejected) (complete : completed path = true) (invalid : valid = false) : rejected = true := by
  subst valid
  have reachable := allowed.2.1
  exact allowed.2.2 (by simpa only [completed, reachable, Bool.not_true, Bool.false_or] using complete)

/-- Execute the supplied source-selected block with this invocation's
ordered initializer stores, retaining its complete checker and effect facts. -/
theorem AtBegin.runBlock {file : OriginalFile} {info : PackageBindings.Metadata} {option : Option Source}
    {raw : Arguments.Runtime.Arguments} {initial before read final rows checks inherited}
    (source : AtBegin (originalMain file info.stateSchema .empty {} option info) (sourceMainInputs info.stateSchema option raw)
      initial before read final rows checks inherited) (schema : info.stateSchema.Valid)
    (library : RoutineLibrary) (libraryTyped : library.environment.Typed info.stateSchema)
    (localOn : library.environment.LocalOn library.effects) (procedures : library.ValidProcedures info.stateSchema)
    (assigned output : Bool) {after code kind}
    (block : BlockAt file (bodyEntry file read assigned output) info ⟨final.functions, final.procedures, library⟩ after code kind)
    (complete : completed after.scan.facts.path = true) (quiet : after.scan.outputOnInvalid = false) :
    let args := sourceMainInputs info.stateSchema option raw
    let start := bodyEntry file read assigned output
    let env : Statements.Environment := ⟨final.functions, final.procedures, library⟩
    ∃ stores result, Executed file start info args before rows checks env after code stores result kind := by
  let env : Statements.Environment := ⟨final.functions, final.procedures, library⟩
  obtain ⟨_, declarations, stores, elaborated, fit⟩ := source.enter schema assigned output
  have callable : ProcedureCall.Callable env info.stateSchema := ⟨source.ready.procedures, libraryTyped, localOn.footprints, procedures⟩
  obtain ⟨bodyChecks, result, ran, fitted, progress⟩ := block.execute source.ready.functions callable schema fit
  have path : after.scan.facts.path.Allows result.inputValid result.input.length (result.effects.contains .reject) := fitted.allowed.1
  exact ⟨stores, result, block, declarations, elaborated, bodyChecks, ran, fitted, progress.input, progress.inputValid,
    (fun invalid => invalidRejected path complete (progress.inputValid.trans invalid)),
    fun invalid => progress.extension.from_empty invalid quiet⟩

theorem AtBegin.run {file : OriginalFile} {info : PackageBindings.Metadata} {option : Option Source} {raw : Arguments.Runtime.Arguments}
    {initial before read final rows checks inherited}
    (source : AtBegin (originalMain file info.stateSchema .empty {} option info) (sourceMainInputs info.stateSchema option raw)
      initial before read final rows checks inherited)
    (valid : file.Valid) (typed : info.Typed) (schema : info.stateSchema.Valid)
    (earlier : ∀ state ∈ info.states, state.name.first < file.first) (library : RoutineLibrary)
    (members : library.effects = ApplicationPackageCalls.completedEnvironment info)
    (libraryTyped : library.environment.Typed info.stateSchema) (localOn : library.environment.LocalOn library.effects)
    (procedures : library.ValidProcedures info.stateSchema) (slots : ExpressionFunctions.PackageNative.ProcedureSlots info library)
    (kind : BodyKind) (assigned output : Bool)
    (accepted : (mainScan file kind (bodyEntry file read assigned output) info).scan.position ≠ 0)
    (complete : completed (mainScan file kind (bodyEntry file read assigned output) info).scan.facts.path = true)
    (quiet : (mainScan file kind (bodyEntry file read assigned output) info).scan.outputOnInvalid = false) :
    let args := sourceMainInputs info.stateSchema option raw
    let start := bodyEntry file read assigned output
    let env : Statements.Environment := ⟨final.functions, final.procedures, library⟩
    ∃ code stores result, Executed file start info args before rows checks env (mainScan file kind start info) code stores result kind := by
  obtain ⟨code, block⟩ := source.blockAt valid typed earlier library members localOn slots kind assigned output accepted
  exact ⟨code, source.runBlock schema library libraryTyped localOn procedures assigned output block complete quiet⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
