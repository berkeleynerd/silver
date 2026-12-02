module

public import Silver.ScalarInitializerPackedToolAssurance
public import Silver.ScalarInitializerPackedNativeCalls
public import Silver.ScalarInitializerApplicationBoundary
public import Silver.ScalarInitializerApplicationUnitSource
public import Silver.ApplicationPackageDeclarationsReaderExecution
public import Silver.ApplicationPackageDeclarationsSourceChecks
public import Silver.StaticBooleanActualSource
public import Silver.ApplicationUnitsSourceBridge

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence
open BooleanElaboration.Native.SourceImports
open Silver.ApplicationPackageOriginal.OriginalTools (Tools)

/-- The package specification callback executes the selected source tree with
its actual text and metadata. The signature returns through the same reader
at every declaration and for every initial scratch store and backing. -/
theorem original_specification_call (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    {sources : ApplicationUnits.Bundle} (represented : sources.Representable) (ambient : ApplicationNative.Locals)
    (procedures : ApplicationPackageProcedure.ProcedureCalls) (backing : ApplicationPackageDeclarations.Control.Backing)
    (text : Source) (info : PackageBindings.Metadata) (result : ApplicationAdmission.SpecificationResult) :
    ApplicationPackageBodies.SourceChecks.ordinaryProcedure "package_spec_at" Source.outputBodyTokens =
      some (ApplicationPackageDeclarations.SpecificationNative.body.render
        ApplicationPackageDeclarations.SpecificationNative.functionNames) ∧
    (ApplicationPackageDeclarations.SpecificationNative.body.Exec
      (ApplicationPackageDeclarations.SpecificationNative.functions (ApplicationPackageDeclarations.modelSpecificationCalls reader))
      {procedures with signature := ApplicationPackageDeclarations.readSignature} backing
      (ApplicationPackageDeclarations.SpecificationNative.inputLocals ambient text info)
      (fun store => result = ApplicationPackageDeclarations.SpecificationNative.projectResult store) ↔
      result = (imports.wrapper reader sources represented ambient).packageSpecification text info) :=
  ⟨ApplicationPackageDeclarations.ReaderSourceChecks.specification_actual_checked.bodySource,
   ApplicationPackageDeclarations.specification_reader_exec reader procedures backing ambient text info result⟩

noncomputable def OuterReaders.toolContext (outer : OuterReaders) (base : Imports)
    (user : ScalarExpression.Native.OutputReader.FlatReader.UserCall) (ambient : ApplicationNative.Locals) : CurrentTools.Context :=
  ⟨outer.install base, Current.Library.canonical BooleanElaboration.Native.SourceChecks.actual_checked user,
   Source.outputBodyTokens, BooleanElaboration.Native.SourceChecks.actual_checked, ambient⟩

/-- Fits and Pack feed the same three original byte sequences to parsing,
obligation generation and compilation. The chosen reading retains its initial
stores, executed package routines and Main for every input and environment. -/
theorem packed_source_execution (outer : OuterReaders) (base : Imports)
    (user : ScalarExpression.Native.OutputReader.FlatReader.UserCall) (ambient : ApplicationNative.Locals)
    (units : ApplicationUnits.Native.Calls) (source : ApplicationUnits.InterpretedSource units)
    (specification body main : ApplicationUnits.Native.SourceValue) (fits : units.fits specification body main = true)
    {Artifact : Type} {tools : Tools Artifact} (contract : CurrentTools.ToolContract (outer.toolContext base user ambient) tools) :
    let context := outer.toolContext base user ambient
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
    (user : ScalarExpression.Native.OutputReader.FlatReader.UserCall) (ambient : ApplicationNative.Locals)
    (units : ApplicationUnits.Native.Calls) (source : ApplicationUnits.InterpretedSource units)
    (storage : ApplicationPackageSourceBridge.WrapperStorage)
    (specification body main : ApplicationUnits.Native.SourceValue) (fits : units.fits specification body main = true)
    {Artifact : Type} {tools : Tools Artifact} (contract : CurrentTools.ToolContract (outer.toolContext base user ambient) tools) :
    let context := outer.toolContext base user ambient
    let sources := units.pack specification body main
    let room := (ApplicationUnits.fits_iff ..).mp
      ((ApplicationUnits.interpreted_fits units source specification body main).symm.trans fits)
    let original := ApplicationUnits.SourceBridge.original_units units source specification body main room
    let calls := PackedNative.callees outer base units context.booleans.condition sources original.1.1 storage
    (ApplicationAdmission.Native.analyzeBody.eval calls (context.locals sources)).accepted = true →
      (units.unitSource sources .packageSpecification).bytes = specification.bytes ∧
      (units.unitSource sources .packageBody).bytes = body.bytes ∧
      (units.unitSource sources .mainBody).bytes = main.bytes ∧
      ∃ reading : CurrentTools.Reading context sources, ∃ artifact steps,
        CurrentTools.Execution tools reading artifact steps := by
  dsimp only
  intro accepted
  let context := outer.toolContext base user ambient
  let sources := units.pack specification body main
  have room := (ApplicationUnits.fits_iff ..).mp
    ((ApplicationUnits.interpreted_fits units source specification body main).symm.trans fits)
  have original := ApplicationUnits.SourceBridge.original_units units source specification body main room
  have same := PackedNative.analyze outer base units source context.booleans.condition
    (context.locals sources) original.1.1 storage
  exact packed_source_execution outer base user ambient units source specification body main fits contract
    ((congrArg ApplicationAdmission.AnalysisResult.accepted same).symm.trans accepted)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
