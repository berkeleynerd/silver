module

public import Silver.ScalarInitializerPackedToolAssurance
public import Silver.ScalarInitializerPackedContext
public import Silver.ProtectedPackageSpecificationMeaning
public import Silver.ProtectedPackageSpecificationActual
public import Silver.ScalarInitializerApplicationBoundary
public import Silver.ApplicationPackageDeclarationsReaderExecution
public import Silver.ApplicationPackageDeclarationsSourceChecks
public import Silver.StaticBooleanActualSource
public import Silver.ApplicationUnitsSourceBridge

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence
open BooleanElaboration.Native.SourceImports
open Silver.ApplicationPackageOriginal.OriginalTools (Tools)

/-- The Current specification tree and its original source/header/record
interfaces agree with the full protected reader on arbitrary scratch stores. -/
theorem original_specification_call (reader : BooleanElaboration.Native.Reader)
    (ambient : ApplicationNative.Locals)
    (procedures : ApplicationPackageProcedure.ProcedureCalls)
    (backing : ApplicationPackageDeclarations.Control.Backing)
    (text : Source) (info : PackageBindings.Metadata) (result : ApplicationAdmission.SpecificationResult) :
    Packages.ProtectedObjects.Specification.Native.PackageChecked Source.outputBodyTokens Source.packageBindingsSpecTokens ∧
      (Packages.ProtectedObjects.Specification.Native.packageBody.Exec
        (ApplicationPackageDeclarations.SpecificationNative.functions (ApplicationPackageDeclarations.modelSpecificationCalls reader))
        (Packages.ProtectedObjects.Specification.Native.modelProcedures reader procedures) backing
        (ApplicationPackageDeclarations.SpecificationNative.inputLocals ambient text info)
        (fun store => result = ApplicationPackageDeclarations.SpecificationNative.projectResult store) ↔
        result = Packages.ProtectedObjects.Specification.readPackage reader text info) :=
  ⟨Packages.ProtectedObjects.Specification.Native.package_actual,
    Packages.ProtectedObjects.Specification.Native.package_body_exec reader procedures backing ambient text info result⟩

noncomputable def OuterReaders.toolContext (outer : OuterReaders) (base : Imports)
    (readers : PackedReaders) (ambient : ApplicationNative.Locals)
    (storage : ApplicationPackageSourceBridge.WrapperStorage) : CurrentTools.Context :=
  readers.context outer base ambient storage

/-- Fits and Pack feed the same three original byte sequences to parsing,
obligation generation and compilation. The chosen reading retains its initial
stores, executed package routines and Main for every input and environment. -/
theorem packed_source_execution (outer : OuterReaders) (base : Imports)
    (readers : PackedReaders) (ambient : ApplicationNative.Locals)
    (units : ApplicationUnits.Native.Calls) (source : ApplicationUnits.InterpretedSource units)
    (storage : ApplicationPackageSourceBridge.WrapperStorage)
    (specification body main : ApplicationUnits.Native.SourceValue) (fits : units.fits specification body main = true)
    {Artifact : Type} {tools : Tools Artifact} (contract : CurrentTools.ToolContract (outer.toolContext base readers ambient storage) tools) :
    let context := outer.toolContext base readers ambient storage
    let sources := units.pack specification body main
    let room := (ApplicationUnits.fits_iff ..).mp
      ((ApplicationUnits.interpreted_fits units source specification body main).symm.trans fits)
    let original := ApplicationUnits.SourceBridge.original_units units source specification body main room
    (context.answer sources original.1.1).accepted = true →
      (units.unitSource sources .packageSpecification).bytes = specification.bytes ∧
      (units.unitSource sources .packageBody).bytes = body.bytes ∧
      (units.unitSource sources .mainBody).bytes = main.bytes ∧
      ∃ reading : CurrentTools.Reading context sources, ∃ artifact steps,
        CurrentTools.Execution tools reading artifact steps := by
  dsimp only
  intro accepted
  have room := (ApplicationUnits.fits_iff ..).mp
    ((ApplicationUnits.interpreted_fits units source specification body main).symm.trans fits)
  have original := ApplicationUnits.SourceBridge.original_units units source specification body main room
  exact ⟨original.2.1, original.2.2.1, original.2.2.2.1,
    CurrentTools.admitted_execution contract ⟨original.1.1, accepted⟩⟩

/-- Acceptance by the native wrapper supplies this same execution on the
three original files. Charge, specification, package body, Main and the final
guards run with their own native stores before the pipeline is selected. -/
theorem packed_native_execution (outer : OuterReaders) (base : Imports)
    (readers : PackedReaders) (ambient : ApplicationNative.Locals)
    (units : ApplicationUnits.Native.Calls) (source : ApplicationUnits.InterpretedSource units)
    (storage : ApplicationPackageSourceBridge.WrapperStorage)
    (specification body main : ApplicationUnits.Native.SourceValue) (fits : units.fits specification body main = true)
    {Artifact : Type} {tools : Tools Artifact} (contract : CurrentTools.ToolContract (outer.toolContext base readers ambient storage) tools) :
    let context := outer.toolContext base readers ambient storage
    let sources := units.pack specification body main
    let room := (ApplicationUnits.fits_iff ..).mp
      ((ApplicationUnits.interpreted_fits units source specification body main).symm.trans fits)
    let original := ApplicationUnits.SourceBridge.original_units units source specification body main room
    let calls := CurrentOuter.callees outer units storage (context.callbacks sources original.1.1)
    (ApplicationAdmission.Native.analyzeBody.eval calls (context.locals sources)).accepted = true →
      (units.unitSource sources .packageSpecification).bytes = specification.bytes ∧
      (units.unitSource sources .packageBody).bytes = body.bytes ∧
      (units.unitSource sources .mainBody).bytes = main.bytes ∧
      ∃ reading : CurrentTools.Reading context sources, ∃ artifact steps,
        CurrentTools.Execution tools reading artifact steps := by
  dsimp only
  intro accepted
  let context := outer.toolContext base readers ambient storage
  let sources := units.pack specification body main
  have room := (ApplicationUnits.fits_iff ..).mp
    ((ApplicationUnits.interpreted_fits units source specification body main).symm.trans fits)
  have original := ApplicationUnits.SourceBridge.original_units units source specification body main room
  have same := CurrentOuter.analyze outer units source storage (context.callbacks sources original.1.1)
    rfl rfl rfl (context.locals sources) original.1.1
  exact packed_source_execution outer base readers ambient units source storage specification body main fits contract
    ((congrArg ApplicationAdmission.AnalysisResult.accepted same).symm.trans accepted)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
