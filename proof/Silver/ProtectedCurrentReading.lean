module

public import Silver.ProtectedCurrentInventory
public import Silver.ProtectedCurrentMain

@[expose] public section
noncomputable section

namespace Silver.ApplicationAdmission.Current
open Compose Predicate Packages PackageBindings ApplicationUnits ApplicationPackageDeclarations ApplicationPackageMain
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed ScalarFunctions.ExpressionFunctions
open ScalarFunctions.ExpressionFunctions.PackageNative
open MainPhysical MainWalk MainPhysical.WorkerScanner

variable {sources : Bundle}
  {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
  {reader cells base ambient calls result}

/-- One source selection retains the package's exact library chain, Main's
declarations and full executable body, and the native entry, scan and result.
The package initializer value bridge is not supplied by this record. -/
structure MainReading (physical : ConditionNative.Reached.PhysicalLibrary)
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (other : ApplicationPackageMain.Calls) (mainAmbient : ApplicationNative.Locals) where
  inventory : PackageInventory physical parsed
  main : CurrentMain.Reading physical.toPhysicalWorkers other sources parsed.specification.exports
    parsed.body.info inventory.functions inventory.library
  ready : PrefixFacts parsed.body.info main.final.functions inventory.library
  actual : physicalMain physical other mainAmbient sources parsed.specification.exports parsed.body.info = result
  entered : PackageMain.entered (CurrentMain.calls other sources parsed.specification.exports parsed.body.info)
    sources parsed.specification.exports parsed.body.info =
    (packageBody sources (packageDeclarations (bodyHelpers other) sources parsed.specification.exports parsed.body.info)).state
  scanned :
    let invoked := CurrentMain.calls other sources parsed.specification.exports parsed.body.info
    let start := packageBody sources (packageDeclarations (bodyHelpers other) sources parsed.specification.exports parsed.body.info)
    PackageMain.scanned invoked (textOf sources) parsed.body.info
      (PackageMain.entered invoked sources parsed.specification.exports parsed.body.info) =
      fullMainScan (.packed sources .mainBody) start parsed.body.info
  completed :
    let file := OriginalFile.packed sources .mainBody
    let start := packageBody sources (packageDeclarations (bodyHelpers other) sources parsed.specification.exports parsed.body.info)
    PackageMain.Completed (CurrentMain.calls other sources parsed.specification.exports parsed.body.info)
      file.prefixBytes parsed.body.info
      (mainDeclaration (CurrentMain.calls other sources parsed.specification.exports parsed.body.info).helpers sources parsed.body.info)
      start.state (packageIOLoaded (bodyHelpers other) sources parsed.body.info)
      (fullMainScan file start parsed.body.info) result

/-- Construct inventories and Main together. The Main selection consumes the
very final prefix and library retained by the package inventories. -/
theorem ParsedPackage.checked_reading
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (physical : ConditionNative.Reached.PhysicalLibrary) (other : ApplicationPackageMain.Calls)
    (valid : sources.Valid) (mainAmbient : ApplicationNative.Locals)
    (actual : physicalMain physical other mainAmbient sources parsed.specification.exports parsed.body.info = result)
    (accepted : result.accepted = true) : Nonempty (MainReading physical parsed other mainAmbient) := by
  obtain ⟨inventory⟩ := parsed.inventory physical valid
  have domains := parsed.mainDomains valid
  have reference : PackageMain.invoke (CurrentMain.calls other sources parsed.specification.exports parsed.body.info)
      mainAmbient sources parsed.specification.exports parsed.body.info = result :=
    (parsed.main_worker physical other valid mainAmbient).symm.trans actual
  have passed : (PackageMain.invoke (CurrentMain.calls other sources parsed.specification.exports parsed.body.info)
      mainAmbient sources parsed.specification.exports parsed.body.info).accepted = true := by
    rw [reference]
    exact accepted
  obtain ⟨entered, scanned, completed, main, ready⟩ := CurrentMain.selectedExecution physical other valid parsed.exports
    domains.2.1 domains.2.2.2 domains.2.2.1 parsed.complete inventory.locals inventory.ready mainAmbient passed
  rw [reference] at completed
  exact ⟨⟨inventory, main, ready, actual, entered, scanned, completed⟩⟩

namespace MainReading
variable {physical : ConditionNative.Reached.PhysicalLibrary}
  {parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result}
  {other : ApplicationPackageMain.Calls} {mainAmbient : ApplicationNative.Locals}

/-- This list joins the retained package inventory with every Main check.
Protected component initializer checks remain the specification consumer's
separate inventory, as recorded by PackageInventory. -/
def checks (reading : MainReading physical parsed other mainAmbient) : List Predicate.Check :=
  reading.inventory.checks ++ reading.main.checks

theorem fragment (reading : MainReading physical parsed other mainAmbient) :
    ∀ check ∈ reading.checks, check.InFragment := by
  intro check member
  exact (List.mem_append.mp member).elim (reading.inventory.fragment check) (reading.main.fragment check)

theorem discharge (reading : MainReading physical parsed other mainAmbient) :
    Semantics.discharge (reading.checks.map Predicate.Check.toObligation) = true ∧
      ∃ steps, steps ≤ reading.checks.length + 1 ∧
        Semantics.DischargeSteps (reading.checks.map Predicate.Check.toObligation) true steps := by
  have finished : Semantics.discharge (reading.checks.map Predicate.Check.toObligation) = true := by
    apply (Semantics.discharge_iff _).mpr
    intro obligation member
    obtain ⟨check, found, rfl⟩ := List.mem_map.mp member
    exact Predicate.Check.fragment_discharge (reading.fragment check found)
  obtain ⟨steps, bound, ran⟩ := Semantics.discharge_terminates (reading.checks.map Predicate.Check.toObligation)
  rw [finished] at ran
  exact ⟨finished, steps, by simpa only [List.length_map] using bound, ran⟩

theorem run_isSome (reading : MainReading physical parsed other mainAmbient)
    (raw : Arguments.Runtime.Arguments) : (reading.main.run raw).isSome := by
  obtain ⟨_, _, reached, _⟩ := reading.main.execution raw
  simp only [reached, Option.isSome_some]

/-- The source-selected declarations and block are fixed before supplying
process arguments. No execution is substituted for another argument list. -/
def runtime (reading : MainReading physical parsed other mainAmbient)
    (raw : Arguments.Runtime.Arguments) : Statements.Runtime :=
  (reading.main.run raw).get (reading.run_isSome raw)

theorem ran (reading : MainReading physical parsed other mainAmbient) (raw : Arguments.Runtime.Arguments) :
    reading.main.run raw = some (reading.runtime raw) := (Option.some_get _).symm

section
attribute [local irreducible] fromHeader packageDeclarations

theorem argumentFlag (reading : MainReading physical parsed other mainAmbient) :
    result.usesArguments = reading.main.option.isSome := by
  have replay := reading.main.declarations.replay [] (reading.main.initialFit [])
  have physical : Cursor.state reading.main.final =
      packageDeclarations (bodyHelpers other) sources parsed.specification.exports parsed.body.info := by
    simpa only [CurrentMain.headerCursor, packageDeclarations, Cursor.state] using replay.physical
  have flag : decide (reading.main.final.parser.dynamicFirst ≠ 0) = reading.main.option.isSome :=
    replay.objects.prefixAtBegin.reader.arguments
  let read := packageDeclarations (bodyHelpers other) sources parsed.specification.exports parsed.body.info
  calc
    result.usesArguments = decide (read.control.dynamicFirst ≠ 0) :=
      congrArg AnalysisResult.usesArguments reading.completed.returned
    _ = decide (reading.main.final.parser.dynamicFirst ≠ 0) :=
      (congrArg (fun s : MainPhysical.State => decide (s.control.dynamicFirst ≠ 0)) physical).symm
    _ = reading.main.option.isSome := flag
end

theorem invalid_trace (reading : MainReading physical parsed other mainAmbient)
    (arguments : result.usesArguments = true) {raw : Arguments.Runtime.Arguments}
    (invalid : Arguments.Runtime.inputIsValid raw = false) :
    Sequence.Effect.reject ∈ (reading.runtime raw).effects ∧ NoOutput (reading.runtime raw).effects := by
  have option : reading.main.option.isSome = true := reading.argumentFlag.symm.trans arguments
  have selected := reading.main.declarations.path.argumentFlag.symm.trans option
  exact reading.main.invalid_trace selected invalid (reading.ran raw)

theorem effects_valid (reading : MainReading physical parsed other mainAmbient)
    (raw : Arguments.Runtime.Arguments) : Sequence.EffectsValid (reading.runtime raw).effects := by
  obtain ⟨_, value, reached, executed⟩ := reading.main.execution raw
  rw [Option.some.inj ((reading.ran raw).symm.trans reached)]
  exact executed.fitted.effects

def observe (reading : MainReading physical parsed other mainAmbient)
    (environment : Sequence.Environment) : Output.Runtime.ProcessResult :=
  Sequence.executeEffects environment.output 0 (reading.runtime environment.arguments).effects

theorem invalid_observation (reading : MainReading physical parsed other mainAmbient)
    (arguments : result.usesArguments = true) (environment : Sequence.Environment)
    (invalid : Arguments.Runtime.inputIsValid environment.arguments = false) :
    Sequence.Effect.reject ∈ (reading.runtime environment.arguments).effects ∧
      NoOutput (reading.runtime environment.arguments).effects ∧ reading.observe environment = ⟨1, []⟩ := by
  have trace := reading.invalid_trace arguments invalid
  exact ⟨trace.1, trace.2, noOutput_rejected_effects _ trace.2 trace.1 environment.output 0⟩

theorem specified (reading : MainReading physical parsed other mainAmbient) (environment : Sequence.Environment) :
    Sequence.TraceOutcome environment.output 0 (reading.runtime environment.arguments).effects (reading.observe environment) :=
  Sequence.effects_execution_specified _ _ _

theorem healthy (reading : MainReading physical parsed other mainAmbient)
    {environment : Sequence.Environment} (ok : environment.Healthy) :
    let effects := (reading.runtime environment.arguments).effects
    reading.observe environment = ⟨Sequence.expectedEffectStatus effects, Sequence.intendedEffectBytes effects⟩ :=
  Sequence.healthy_effects _ ok _ (reading.effects_valid _)

end MainReading
end Silver.ApplicationAdmission.Current
