module

public import Silver.ScalarInitializerPackedSelectedExecution
public import Silver.ScalarExpressionFunctionPackageUnitPrefix
public import Silver.ApplicationPackageUnitTotal
public import Silver.ApplicationAdmissionEquations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions
open ApplicationAdmission ApplicationPackages ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageInitializers ApplicationPackageObjectRows ApplicationPackageExportRows
open ApplicationPackageMain ApplicationPackageFrames

/-- Callbacks shared by the package-unit and Main readers. The specification
reader is a separate parameter so the original Boolean interpretation can be
used for ordered package elaboration. -/
structure Imports where
  cells : ArrayBindings.InitializerCells.Storage
  ordinary : PackageNative.OrdinaryCalls
  main : ApplicationPackageMain.Calls
  allowedSource : Source → Bool
  chargeUnit : Source → Nat → ChargeResult

theorem bodyLength {sources : ApplicationUnits.Bundle} (represented : sources.Representable) :
    (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength := by
  change (sources.pool.take _).length ≤ maxSourceLength
  rw [List.length_take, represented.1]
  exact Nat.min_le_right _ _

noncomputable def Imports.unit (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength) : UnitCalls :=
  PackageNative.mixedUnitCalls reader (expression file)
    (ControlNative.PackageBody.ordinaryCalls file length reader imports.cells imports.ordinary)

private theorem completion_bound (imports : Imports) (reader : BooleanElaboration.Native.Reader) (file : OriginalFile)
    (length : file.prefixBytes.length ≤ maxSourceLength) (text : Source) (globals : ParserState)
    (info : PackageBindings.Metadata) :
    ((imports.unit reader file length).completionAt text globals info).globals.position ≤ text.length + 1 := by
  let c := ControlNative.PackageBody.ordinaryCalls file length reader imports.cells imports.ordinary
  let h := ExpressionFunctions.packageHeader text globals info
  let out := PackageNative.run (expression file) c text globals info
  change out.globals.position ≤ _
  by_cases missing : out.globals.position = 0
  · rw [missing]
    exact Nat.zero_le _
  obtain ⟨_, _, _, _, arm, read, installed⟩ := PackageNative.accepted_arm missing
  rw [show out = arm.install h globals from installed]
  change arm.following ≤ _
  change (if PackageNative.selected text h then PackageNative.Arm.expression
    else .ordinary PackageNative.ordinaryTree).eval (expression file) c text globals h = some arm at read
  split at read
  · change PackageNative.expressionResult globals _ = some arm at read
    unfold PackageNative.expressionResult at read
    split at read
    · contradiction
    · cases read
      dsimp only [expression, NativeBody.implementation, NativeBody.Tree.eval]
      split
      · exact Nat.zero_le _
      · dsimp only [NativeBody.close]
        split
        · exact Nat.zero_le _
        · exact fixedAfter_result_bound text _ ";" false (by decide)
  · change PackageNative.ordinaryBody c text globals h h.catalog = some arm at read
    obtain ⟨_, _, _, _, _, _, _, closed⟩ := PackageNative.ordinary_source read
    obtain ⟨_, _, stored⟩ := PackageNative.checkedEnding_source closed
    rw [stored]
    exact fixedAfter_result_bound text _ ";" false (by decide)

def unitLocals (ambient : ApplicationNative.Locals) (text : Source)
    (exports : ParserState) (info : PackageBindings.Metadata) : ApplicationNative.Locals :=
  ((ambient.set .source "text" text).set .state "exports" exports).set .metadata "info" info

theorem unit_total (imports : Imports) (reader : BooleanElaboration.Native.Reader) (file : OriginalFile)
    (length : file.prefixBytes.length ≤ maxSourceLength) (locals : ApplicationNative.Locals) :
    let c := imports.unit reader file length
    ∃ after, ApplicationPackageUnit.Native.body.eval (ApplicationPackageUnit.Native.modelFunctions c)
      (ApplicationPackageUnit.Native.modelProcedures c) ((locals .source "text").length + 2) locals = some after := by
  apply ApplicationPackageUnit.Native.body_total
  · intro position
    exact fixedAfter_result_bound _ _ ";" false (by decide)
  · intro frame info
    let text := locals .source "text"
    let obj := objectStep (modelObjectCalls reader) text frame info false
    change obj.frame.position ≤ text.length + 1
    by_cases missing : obj.frame.position = 0
    · rw [missing]
      exact Nat.zero_le _
    · exact (objectStep_positions reader text frame info false missing).2.2.2
  · exact completion_bound imports reader file length _

/-- Result of the source-rendered Package_Unit procedure, including the
partially updated metadata on failure. Its two native loops terminate on
every input store using the original source-cursor bounds. -/
noncomputable def Imports.readUnit (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength) (ambient : ApplicationNative.Locals)
    (text : Source) (exports : ParserState) (info : PackageBindings.Metadata) : BodyResult :=
  ApplicationPackageUnit.Native.observed ((unit_total imports reader file length (unitLocals ambient text exports info)).choose)

private theorem executionFuel {step : UnitState → UnitStep} {s result}
    (executed : UnitExecution step s result) : ∃ fuel, unitFuel step fuel s = some result := by
  induction executed with
  | returned done => exact ⟨1, by simp only [unitFuel, done]⟩
  | continued next _ ih =>
    obtain ⟨fuel, rest⟩ := ih
    exact ⟨fuel + 1, by simpa only [unitFuel, next] using rest⟩

theorem unit_history_input (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength) (ambient : ApplicationNative.Locals)
    (text : Source) (exports : ParserState) (info : PackageBindings.Metadata) :
    ∃ fuel, packageBodyFuel (imports.unit reader file length) fuel text exports info =
      some (imports.readUnit reader file length ambient text exports info) := by
  let c := imports.unit reader file length
  let actual := unit_total imports reader file length (unitLocals ambient text exports info)
  let out := ApplicationPackageUnit.Native.observed actual.choose
  have evaluated := ApplicationPackageUnit.Native.body_simulation actual.choose_spec
  change (match startUnit c text exports info with
    | .returned answer => out = answer
    | .continued s => UnitExecution (unitStep c text) s out) at evaluated
  change ∃ fuel, packageBodyFuel c fuel text exports info = some out
  unfold packageBodyFuel
  cases first : startUnit c text exports info with
  | returned answer =>
    rw [first] at evaluated
    exact ⟨0, congrArg some evaluated.symm⟩
  | continued s =>
    rw [first] at evaluated
    exact executionFuel evaluated

noncomputable def Imports.wrapper (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : ApplicationUnits.Bundle) (represented : sources.Representable) (ambient : ApplicationNative.Locals) :
    ApplicationAdmission.Calls where
  allowedSource := imports.allowedSource
  chargeUnit := imports.chargeUnit
  stateValid := ApplicationPackageFrames.stateValid
  packageSpecification := readSpecification reader
  packageBody := imports.readUnit reader (.packed sources .packageBody) (bodyLength represented) ambient
  packageMain bundle exports info := PackageMain.invoke (packedCalls imports.main bundle exports info) ambient bundle exports info

/-- One execution keeps the original Main form, chosen runtime argument,
elaborated declarations and body, checked footer, and returned process effects. -/
def Invocation (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (specification : ApplicationAdmission.SpecificationResult) (info : PackageBindings.Metadata) (prior : Prefix)
    (library : RoutineLibrary) (answer : AnalysisResult) (raw : Arguments.Runtime.Arguments) : Prop :=
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers other) sources specification.exports info
  let start := packageBody sources read
  let calls := packedCalls other sources specification.exports info
  let out := mainScan file .application start info
  let args := packageArguments (bodyHelpers other) sources specification.exports info
  let h := packageHeader (bodyHelpers other) sources specification.exports info
  PackageMain.entered calls sources specification.exports info = start.state ∧
    PackageMain.scanned calls (textOf sources) info (PackageMain.entered calls sources specification.exports info) = out ∧
    PackageMain.Completed calls file.prefixBytes info start.state (packageIOLoaded (bodyHelpers other) sources info) out answer ∧
    ∃ option final rows checks code stores result, ChosenArgument file.prefixBytes h args option ∧
      PackageNative.PrefixFacts info final.functions library ∧
      AtBegin (originalMain file info.stateSchema .empty {} option info) (sourceMainInputs info.stateSchema option raw)
        (importedFacts h) (freshStores (publicValues specification.exports)) read final rows checks prior.routines ∧
      Executed file start info (sourceMainInputs info.stateSchema option raw) (freshStores (publicValues specification.exports))
        rows checks ⟨final.functions, final.procedures, library⟩ out code stores result

/-- The native wrapper selects one declaration path, body and check inventory
from the installed package prefix before any process arguments are supplied. -/
def SelectedInvocation (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (specification : ApplicationAdmission.SpecificationResult) (info : PackageBindings.Metadata) (prior : Prefix)
    (library : RoutineLibrary) (answer : AnalysisResult) : Prop :=
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers other) sources specification.exports info
  let start := packageBody sources read
  let calls := packedCalls other sources specification.exports info
  let out := mainScan file .application start info
  PackageMain.entered calls sources specification.exports info = start.state ∧
    PackageMain.scanned calls (textOf sources) info (PackageMain.entered calls sources specification.exports info) = out ∧
    PackageMain.Completed calls file.prefixBytes info start.state (packageIOLoaded (bodyHelpers other) sources info) out answer ∧
    ∃ main : PackedReading other sources specification.exports info prior library,
      PackageNative.PrefixFacts info main.final.functions library

theorem SelectedInvocation.reading {other sources specification info prior library answer}
    (selected : SelectedInvocation other sources specification info prior library answer) :
    ∃ main : PackedReading other sources specification.exports info prior library,
      PackageNative.PrefixFacts info main.final.functions library := selected.2.2.2

section
attribute [local irreducible] fromHeader packageArguments packageHeader mainScan PackageMain.invoke

theorem SelectedInvocation.execute {other sources specification info prior library answer}
    (selected : SelectedInvocation other sources specification info prior library answer) (raw : Arguments.Runtime.Arguments) :
    Invocation other sources specification info prior library answer raw := by
  obtain ⟨entry, scanned, doneBody, main, earlier⟩ := selected
  obtain ⟨stores, result, executed⟩ := main.execute raw
  have replay := main.declarations.replay raw (main.initialFit raw)
  refine ⟨entry, scanned, doneBody, main.option, main.final, main.rows, some main.initial, main.code, stores, result,
    main.declarations.path.chosen, earlier, ?_, executed⟩
  simpa only [packedHeaderCursor, packageDeclarations, Cursor.state] using replay
end

structure Program (imports : Imports) (reader : BooleanElaboration.Native.Reader) (sources : ApplicationUnits.Bundle)
    (represented : sources.Representable) (ambient : ApplicationNative.Locals) (answer : AnalysisResult) where
  specification : ApplicationAdmission.SpecificationResult
  packageResult : BodyResult
  specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification
  specAccepted : specification.exports.position ≠ 0
  bodyGuard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) specification.exports = true
  complete : PackageBindings.completeMetadata ⟨1, sources.pool.take sources.used⟩ packageResult.info = true
  valid : sources.Valid
  unitResult : imports.readUnit reader (.packed sources .packageBody) (bodyLength represented) ambient
    (sources.prefix .packageBody) specification.exports specification.info = packageResult
  mainResult : PackageMain.invoke (packedCalls imports.main sources specification.exports packageResult.info)
    ambient sources specification.exports packageResult.info = answer
  history : PackageNative.UnitHistory reader (expression (.packed sources .packageBody))
    (ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) (bodyLength represented) reader imports.cells imports.ordinary)
    sources specification packageResult
  routines : Prefix
  library : RoutineLibrary
  routineChecks : List Predicate.Check
  routineSource : history.RoutineInventory routines library routineChecks
  checked : PackageNative.PrefixFacts packageResult.info routines library
  emptyLocals : routines.locals = []
  selected : SelectedInvocation imports.main sources specification packageResult.info routines library answer

/-- The physical package body returns the context-clause flag in the metadata
field read by the package report. -/
theorem Program.packageBodyIOLoaded {imports reader sources represented ambient answer}
    (program : Program imports reader sources represented ambient answer) :
    let clauses := Names.readContext (sources.prefix .packageBody) (sources.units .packageBody).first 0 0
    (imports.readUnit reader (.packed sources .packageBody) (bodyLength represented) ambient
      (sources.prefix .packageBody) program.specification.exports program.specification.info).info.ioLoaded =
        (clauses.ioWith || clauses.argumentsWith) := by
  dsimp only
  rw [program.unitResult]
  exact program.history.ioLoaded

theorem Program.execute {imports reader sources represented ambient answer}
    (program : Program imports reader sources represented ambient answer) (raw : Arguments.Runtime.Arguments) :
    Invocation imports.main sources program.specification program.packageResult.info program.routines program.library answer raw :=
  program.selected.execute raw

theorem accepted_program (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (ambient : ApplicationNative.Locals) (represented : (ambient .bundle "sources").Representable) :
    let sources := ambient .bundle "sources"
    let calls := imports.wrapper reader sources represented ambient
    let answer := ApplicationAdmission.Native.analyzeBody.eval (ApplicationAdmission.Native.modelCallees calls) ambient
    answer.accepted = true → Nonempty (Program imports reader sources represented ambient answer) := by
  dsimp only
  rw [ApplicationAdmission.Native.analyzeBody_meaning]
  intro accepted
  let sources := ambient .bundle "sources"
  let file := OriginalFile.packed sources .packageBody
  let c := imports.wrapper reader sources represented ambient
  let answer := analyzeApplication c sources
  have trace : AcceptedTrace c sources answer := analyzeApplication_trace accepted
  obtain ⟨specification, body, specified, specAccepted, guard, bodyRead, bodyAccepted, complete, mainGuard, mainRead, _⟩ := trace.readers
  have valid : sources.Valid := ⟨represented, trace.layout⟩
  change readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification at specified
  obtain ⟨fuel, unit⟩ := unit_history_input imports reader file (bodyLength represented) ambient
    (sources.prefix .packageBody) specification.exports specification.info
  change imports.readUnit reader file (bodyLength represented) ambient (sources.prefix .packageBody) specification.exports specification.info = body at bodyRead
  rw [bodyRead] at unit
  obtain ⟨history⟩ := PackageNative.original_unit_history reader (expression file)
    (ControlNative.PackageBody.ordinaryCalls file (bodyLength represented) reader imports.cells imports.ordinary)
    sources valid specified specAccepted unit bodyAccepted
  have typed := (history.physical_frames valid specified specAccepted guard complete).1
  obtain ⟨routines, library, checks, previous, empty, ⟨routineSource⟩⟩ := history.physical_inventory valid specified specAccepted guard complete
  have specTyped := readSpecification_typed reader (specification_prefix_valid sources valid .packageSpecification)
    {units := sources.units} (specification_seed_typed sources represented)
  rw [specified] at specTyped
  have framed : ReaderFrame (textOf sources) specification.exports := ⟨specTyped.2.typed, mainGuard⟩
  change PackageMain.invoke (packedCalls imports.main sources specification.exports body.info) ambient sources
    specification.exports body.info = answer at mainRead
  have mainAccepted : (PackageMain.invoke (packedCalls imports.main sources specification.exports body.info) ambient sources
      specification.exports body.info).accepted = true := mainRead.symm ▸ accepted
  refine ⟨⟨specification, body, specified, specAccepted, guard, complete, valid, bodyRead, mainRead,
    history, routines, library, checks, routineSource, previous, empty, ?_⟩⟩
  change SelectedInvocation imports.main sources specification body.info routines library answer
  rw [← mainRead]
  exact packedSelectedExecution imports.main valid specified framed history.final_units typed complete
    empty previous ambient mainAccepted

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
