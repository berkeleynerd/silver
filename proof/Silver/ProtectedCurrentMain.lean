module

public import Silver.ProtectedCurrentLibrary
public import Silver.ProtectedMainCurrentFrame
public import Silver.ProtectedMainWorkerCalls
public import Silver.ProtectedApplicationMainHistory

@[expose] public section
noncomputable section

namespace Silver.ApplicationAdmission.Current
open Compose ApplicationUnits ApplicationPackageDeclarations ApplicationPackageMain
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open MainPhysical MainPhysical.WorkerScanner

/-- The actual accepted package supplies every semantic premise of the Main
worker comparison. Main itself may succeed or reject. -/
theorem ParsedPackage.main_worker {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result}
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (physical : ConditionNative.Reached.PhysicalLibrary) (other : ApplicationPackageMain.Calls)
    (valid : sources.Valid) (mainAmbient : ApplicationNative.Locals) :
    PackageMain.invoke
        (currentPackedMainCalls physical.toPhysicalWorkers other sources parsed.specification.exports parsed.body.info)
        mainAmbient sources parsed.specification.exports parsed.body.info =
      PackageMain.invoke (CurrentMain.calls other sources parsed.specification.exports parsed.body.info)
        mainAmbient sources parsed.specification.exports parsed.body.info := by
  obtain ⟨p, library, ready, empty⟩ := parsed.current_library physical valid
  have domains := parsed.mainDomains valid
  exact current_packed_main_invoke physical other valid parsed.exports domains.2.1 domains.2.2.2
    domains.2.2.1 parsed.complete empty ready mainAmbient

/-- A successful physical Main selects its full original source reading
using the same constructed library as the complete package history. -/
theorem ParsedPackage.main_reading {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result}
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (physical : ConditionNative.Reached.PhysicalLibrary) (other : ApplicationPackageMain.Calls)
    (valid : sources.Valid) (mainAmbient : ApplicationNative.Locals)
    (accepted : (PackageMain.invoke
      (currentPackedMainCalls physical.toPhysicalWorkers other sources parsed.specification.exports parsed.body.info)
      mainAmbient sources parsed.specification.exports parsed.body.info).accepted = true) :
    ∃ p library, PrefixFacts parsed.body.info p library ∧ p.locals = [] ∧
      ∃ main : CurrentMain.Reading physical.toPhysicalWorkers other sources
          parsed.specification.exports parsed.body.info p library,
        PrefixFacts parsed.body.info main.final.functions library := by
  obtain ⟨p, library, ready, empty⟩ := parsed.current_library physical valid
  have domains := parsed.mainDomains valid
  rw [parsed.main_worker physical other valid mainAmbient] at accepted
  obtain ⟨_, _, _, main, final⟩ := CurrentMain.selectedExecution physical other valid parsed.exports
    domains.2.1 domains.2.2.2 domains.2.2.1 parsed.complete empty ready mainAmbient accepted
  exact ⟨p, library, ready, empty, main, final⟩

def physicalMain (physical : ConditionNative.Reached.PhysicalLibrary)
    (other : ApplicationPackageMain.Calls) (ambient : ApplicationNative.Locals)
    (sources : Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : AnalysisResult :=
  PackageMain.invoke (currentPackedMainCalls physical.toPhysicalWorkers other sources exports info)
    ambient sources exports info

def referenceMain (other : ApplicationPackageMain.Calls) (ambient : ApplicationNative.Locals)
    (sources : Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : AnalysisResult :=
  PackageMain.invoke (CurrentMain.calls other sources exports info) ambient sources exports info

/-- Install the current full Main workers behind the original outer guards.
The complete result agrees for arbitrary scratch locals, including every
rejection path; no accepted Main or completed semantic prefix is supplied. -/
theorem physical_main_native (physical : ConditionNative.Reached.PhysicalLibrary)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) (unitAmbient mainAmbient : ApplicationNative.Locals)
    (other : Calls) (mainOther : ApplicationPackageMain.Calls) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable) :
    let sources := locals .bundle "sources"
    let file := OriginalFile.packed sources .packageBody
    let length := MainPhysical.Application.bodyLength represented
    Native.analyzeBody.eval (Native.modelCallees
      {packageCalls reader file length cells base unitAmbient other with
        packageMain := physicalMain physical mainOther mainAmbient}) locals =
      analyzeApplication {packageCalls reader file length cells base unitAmbient other with
        packageMain := referenceMain mainOther mainAmbient} sources := by
  dsimp only
  apply package_main_history_native reader (.packed (locals .bundle "sources") .packageBody)
    (MainPhysical.Application.bodyLength represented) cells base unitAmbient other
    (physicalMain physical mainOther mainAmbient) (referenceMain mainOther mainAmbient) locals represented
  intro valid result parsed
  exact parsed.main_worker physical mainOther valid mainAmbient

end Silver.ApplicationAdmission.Current
