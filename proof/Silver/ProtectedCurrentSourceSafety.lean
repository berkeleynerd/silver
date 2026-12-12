module

public import Silver.ProtectedCurrentSafety
public import Silver.ScalarExpressionCurrentSourceEndpoints

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.CurrentSource
open Compose Occurrence.Mixed ConditionNative ConditionNative.Reached MainPhysical
open ApplicationPackageDeclarations ApplicationPackageSourceBridge
open Packages.ProtectedObjects

/-- Relate the public worker callback on this physical specification prefix
to both original compiler procedures. The inner callback covers arbitrary
frames and metadata, including rejected and partially completed declarations. -/
structure PackedDeclaration (lib : Application.SourceLibraries) (sources : ApplicationUnits.Bundle)
    (represented : sources.Representable) (storage : WrapperStorage)
    (backing : WorkerScanner.PackageCompletion.ObjectStorage) : Prop where
  lexed : Silver.Source.lex Silver.Source.outputProfileBody = some Silver.Source.outputBodyTokens
  outer : Specification.Native.PackageChecked Silver.Source.outputBodyTokens Silver.Source.packageBindingsSpecTokens
  inner : Specification.DeclarationNative.Checked Silver.Source.outputBodyTokens
  declaration :
    let reader := lib.readers.static.condition
    ∀ prior text frame info wanted,
      Specification.DeclarationNative.procedure.Exec (Specification.DeclarationNative.functions reader)
        (Specification.DeclarationNative.procedures storage.procedures) storage.specificationBacking
        (Specification.DeclarationNative.arguments prior text frame info)
        (fun store => wanted = Specification.DeclarationNative.result store) ↔
        wanted = (Specification.Native.modelProcedures reader storage.procedures).protectedSpec text frame info
  packageResult :
    let reader := lib.readers.static.condition
    let actual := WorkerScanner.PackedApplication.callees lib sources represented storage backing
    let text := sources.prefix .packageSpecification
    ∀ info wanted,
      Specification.Native.packageBody.Exec (SpecificationNative.functions (modelSpecificationCalls reader))
        (Specification.Native.modelProcedures reader storage.procedures) storage.specificationBacking
        (SpecificationNative.inputLocals storage.specification text info)
        (fun store => wanted = SpecificationNative.projectResult store) ↔
        wanted = actual.packageSpecification text info

/-- The certificate and the callback comparison do not require acceptance
of the specification, package body or Main. -/
theorem packed_declaration (lib : Application.SourceLibraries) {sources : ApplicationUnits.Bundle}
    (valid : sources.Valid) (storage : WrapperStorage)
    (backing : WorkerScanner.PackageCompletion.ObjectStorage) :
    PackedDeclaration lib sources valid.1 storage backing := by
  refine ⟨ApplicationPackageSourceBridge.Actual.checked_source.implementation, Specification.Native.package_actual,
    ApplicationPackageSourceBridge.Actual.checked_source.protectedDeclaration, Specification.Admission.declaration_call _ _ _, ?_⟩
  dsimp only
  intro info wanted
  have known : WorkerScanner.PackageGlobals.ConditionAgreement lib.readers.physical :=
    @WorkerScanner.PackageGlobals.observed_condition lib.readers.physical
  have same := WorkerScanner.PackageSpecification.selected_equal lib.readers.physical lib.readers.static
    known sources valid storage backing info
  exact (Specification.Native.package_body_exec lib.readers.static.condition storage.procedures
    storage.specificationBacking storage.specification (sources.prefix .packageSpecification) info wanted).trans
    (Iff.of_eq (congrArg (wanted = ·) same.symm))

/-- Extend the public packed endpoint without changing its worker hypotheses
or tool contract. The selected declaration, post-Main metadata, execution
and action history all refer to the same original bundle and reading. -/
theorem packed_safety (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers)
    (outer : Application.OuterReaders) (units : ApplicationUnits.Native.Calls)
    (unitSource : ApplicationUnits.InterpretedSource units) (cells : ArrayBindings.InitializerCells.Storage)
    (ambient : ApplicationNative.Locals) (storage : WrapperStorage)
    (backing : WorkerScanner.PackageCompletion.ObjectStorage)
    {sources : ApplicationUnits.Bundle} (represented : sources.Representable)
    {Artifact : Type} {tools : Silver.ApplicationPackageOriginal.OriginalTools.Tools Artifact}
    (toolContract : Application.CurrentTools.ToolContract
      ((libraries workers execution contracts outer units unitSource cells).context ambient storage) tools) :
    let lib := libraries workers execution contracts outer units unitSource cells
    let ctx := lib.context ambient storage
    let actual := WorkerScanner.PackedApplication.callees lib sources represented storage backing
    let answer := ApplicationAdmission.Native.analyzeBody.eval actual (ctx.locals sources)
    answer.accepted = true →
      ApplicationPackageSourceBridge.Actual.CheckedSource ∧ Correspondence (readers workers execution contracts).physical ∧
      PackedDeclaration lib sources represented storage backing ∧
      ∃ reading : Application.CurrentTools.Reading ctx sources, ∃ artifact steps,
        Application.CurrentTools.CheckedExecution tools reading artifact steps ∧
        actual.packageSpecification (units.unitPrefix sources .packageSpecification).bytes
          {units := sources.units} = reading.program.specification ∧
        answer.packageInfo = reading.metadata ∧ Nonempty reading.Safety := by
  dsimp only
  intro accepted
  obtain ⟨checked, correspondence, reading, artifact, steps, proceeded⟩ :=
    packed workers execution contracts outer units unitSource cells ambient storage backing
      represented toolContract accepted
  let lib := libraries workers execution contracts outer units unitSource cells
  let ctx := lib.context ambient storage
  have declared := packed_declaration lib reading.valid storage backing
  refine ⟨checked, correspondence, declared, reading, artifact, steps, proceeded, ?_, ?_, reading.protected_safety⟩
  · have original := congrArg ApplicationUnits.Native.SourceValue.bytes
      (ApplicationUnits.interpreted_prefix units unitSource sources reading.valid .packageSpecification)
    rw [original]
    apply Eq.symm
    apply (declared.packageResult _ _).mp
    exact (Specification.Native.package_body_exec ..).mpr reading.program.specified.symm
  · exact congrArg ApplicationAdmission.AnalysisResult.packageInfo
      (WorkerScanner.PackedApplication.analyze lib (ctx.locals sources) represented storage backing)

end Silver.ScalarFunctions.Initializers.CurrentSource
