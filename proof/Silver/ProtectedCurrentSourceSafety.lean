module

public import Silver.ProtectedObserved
public import Silver.ProtectedPhysicalComponents
public import Silver.ScalarExpressionCurrentSourceEndpoints

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.CurrentSource
open Compose Occurrence.Mixed ConditionNative ConditionNative.Reached MainPhysical
open ApplicationPackageDeclarations ApplicationPackageSourceBridge
open Packages.ProtectedObjects

/-- Relate the public worker callback on this physical specification prefix
to both original compiler procedures. The model equation covers arbitrary
frames and metadata. Every reached declaration additionally executes with
the selected physical field workers, including partial and rejected paths. -/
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
  physicalComponents : WorkerScanner.PackageSpecification.ComponentExecution
    lib.readers.physical lib.readers.static sources storage backing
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
    ApplicationPackageSourceBridge.Actual.checked_source.protectedDeclaration, Specification.Admission.declaration_call _ _ _,
    WorkerScanner.PackageSpecification.component_execution lib.readers.physical lib.readers.static valid storage backing, ?_⟩
  dsimp only
  intro info wanted
  have known : WorkerScanner.PackageGlobals.ConditionAgreement lib.readers.physical :=
    @WorkerScanner.PackageGlobals.observed_condition lib.readers.physical
  have same := WorkerScanner.PackageSpecification.selected_equal lib.readers.physical lib.readers.static
    known sources valid storage backing info
  exact (Specification.Native.package_body_exec lib.readers.static.condition storage.procedures
    storage.specificationBacking storage.specification (sources.prefix .packageSpecification) info wanted).trans
    (Iff.of_eq (congrArg (wanted = ·) same.symm))

open Application.CurrentTools

/-- The accepted physical callbacks select the original reading. The
protected pipeline supplies both the structural duties and the ordinary
checked execution on one job. Ordered acquisitions refer to that same
reading for every argument vector. Under the external producer and
workspace premises the indexed proof files yield the projected guard
result for this artifact and this execution's exact step count. -/
theorem packed_safety (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers)
    (outer : Application.OuterReaders) (units : ApplicationUnits.Native.Calls)
    (unitSource : ApplicationUnits.InterpretedSource units) (cells : ArrayBindings.InitializerCells.Storage)
    (ambient : ApplicationNative.Locals) (storage : WrapperStorage)
    (backing : WorkerScanner.PackageCompletion.ObjectStorage)
    {sources : ApplicationUnits.Bundle} (represented : sources.Representable)
    {host : Protected.Driver.Host} {Artifact : Type} {tools : Protected.Tools Artifact}
    (toolContract : Protected.Contract
      ((libraries workers execution contracts outer units unitSource cells).context ambient storage) host tools) :
    let lib := libraries workers execution contracts outer units unitSource cells
    let ctx := lib.context ambient storage
    let actual := WorkerScanner.PackedApplication.callees lib sources represented storage backing
    let answer := ApplicationAdmission.Native.analyzeBody.eval actual (ctx.locals sources)
    answer.accepted = true →
      ApplicationPackageSourceBridge.Actual.CheckedSource ∧ Correspondence (readers workers execution contracts).physical ∧
      PackedDeclaration lib sources represented storage backing ∧
      ∃ reading : Application.CurrentTools.Reading ctx sources, ∃ artifact steps,
        Protected.Execution host tools reading artifact steps ∧
        Protected.Observed host tools reading artifact steps ∧
        CheckedExecution (tools.project (Protected.Driver.job host reading)) reading artifact steps ∧
        actual.packageSpecification (units.unitPrefix sources .packageSpecification).bytes
          {units := sources.units} = reading.program.specification ∧
        answer.packageInfo = reading.metadata ∧ Nonempty reading.EnvironmentSafety := by
  dsimp only
  intro accepted
  let lib := libraries workers execution contracts outer units unitSource cells
  let ctx := lib.context ambient storage
  have same := WorkerScanner.PackedApplication.analyze lib (ctx.locals sources) represented storage backing
  have admitted : ctx.Admitted sources :=
    ⟨represented, (congrArg ApplicationAdmission.AnalysisResult.accepted same).symm.trans accepted⟩
  obtain ⟨reading⟩ := ctx.reading admitted
  obtain ⟨safe, artifact, steps, compiled, proceeded⟩ := protected_execution toolContract reading
  have declared := packed_declaration lib reading.valid storage backing
  refine ⟨ApplicationPackageSourceBridge.Actual.checked_source, actual_correspondence _, declared,
    reading, artifact, steps, compiled, compiled.observed, proceeded, ?_, ?_, safe⟩
  · have original := congrArg ApplicationUnits.Native.SourceValue.bytes
      (ApplicationUnits.interpreted_prefix units unitSource sources reading.valid .packageSpecification)
    rw [original]
    apply Eq.symm
    apply (declared.packageResult _ _).mp
    exact (Specification.Native.package_body_exec ..).mpr reading.program.specified.symm
  · exact congrArg ApplicationAdmission.AnalysisResult.packageInfo same

end Silver.ScalarFunctions.Initializers.CurrentSource
