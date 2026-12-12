module

public import Silver.ProtectedPhysicalCompletion
public import Silver.ProtectedPhysicalUnit
public import Silver.ScalarWorkerPackageGlobalAgreement

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageUnit
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions PackageNative
open ApplicationUnits ApplicationAdmission ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageSourceBridge (WrapperStorage)
open MainPhysical.Application Packages.ProtectedObjects

/-- The public endpoint discharges the complete callback comparison on the
source-derived domain, including every protected and ordinary completion. -/
theorem equal_using (r : PackedReaders) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (valid : sources.Valid) (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage)
    {spec : ApplicationAdmission.SpecificationResult}
    (specified : Specification.readPackage reader (sources.prefix .packageSpecification) {units := sources.units} = spec)
    (accepted : spec.exports.position ≠ 0)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true)
    (admit : PackageGlobals.BooleanReader)
    (object : ∀ state, ReaderFrame (sources.prefix .packageBody) state →
      PackageNoCalls.GlobalScope (sources.prefix .packageBody) state →
      (sources.units .packageBody).first ≤ state.position → ∀ info,
        PackageGlobals.read r.physical.toPhysicalWorkers reader backing admit (sources.prefix .packageBody) state info =
          ⟨objectStep (modelObjectCalls reader) (sources.prefix .packageBody) state info false, PackageBindings.emptyStateSet⟩) :
    read r.physical.toPhysicalWorkers imports reader sources valid.1 storage backing
        (sources.prefix .packageBody) spec.exports spec.info admit =
      PackageReaders.readUnit (.packed sources .packageBody) (bodyLength valid.1) reader imports.cells
        imports.ordinary storage.unit (sources.prefix .packageBody) spec.exports spec.info := by
  exact equal_of_completions r.physical.toPhysicalWorkers imports reader sources valid storage backing
    specified accepted guard admit
    (fun globals info prior => PackageCompletion.equal r backing imports.ordinary valid
      (specification_prefix_valid sources valid .packageBody) prior) object

theorem equal (r : PackedReaders) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (valid : sources.Valid) (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage)
    {spec : ApplicationAdmission.SpecificationResult}
    (specified : Specification.readPackage reader (sources.prefix .packageSpecification) {units := sources.units} = spec)
    (accepted : spec.exports.position ≠ 0)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true) :
    read r.physical.toPhysicalWorkers imports reader sources valid.1 storage backing (sources.prefix .packageBody) spec.exports spec.info =
      PackageReaders.readUnit (.packed sources .packageBody) (bodyLength valid.1) reader imports.cells
        imports.ordinary storage.unit (sources.prefix .packageBody) spec.exports spec.info := by
  apply equal_using r imports reader sources valid storage backing specified accepted guard booleanInitializerAfter
  intro state framed _ _ info
  exact PackageGlobals.integer_object r.physical reader backing (specification_prefix_valid sources valid .packageBody) state framed info

theorem selected_equal (r : PackedReaders) (imports : Imports) (known : PackageGlobals.ConditionAgreement r.physical)
    (sources : Bundle) (valid : sources.Valid) (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage)
    {spec : ApplicationAdmission.SpecificationResult}
    (specified : Specification.readPackage r.static.condition (sources.prefix .packageSpecification) {units := sources.units} = spec)
    (accepted : spec.exports.position ≠ 0)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true) :
    read r.physical.toPhysicalWorkers imports r.static.condition sources valid.1 storage backing (sources.prefix .packageBody)
        spec.exports spec.info (PackageGlobals.flag r.physical.toPhysicalWorkers backing) =
      PackageReaders.readUnit (.packed sources .packageBody) (bodyLength valid.1) r.static.condition imports.cells
        imports.ordinary storage.unit (sources.prefix .packageBody) spec.exports spec.info := by
  apply equal_using r imports r.static.condition sources valid storage backing specified accepted guard
  intro state framed scope first info
  exact PackageGlobals.selected_object (file := .packed sources .packageBody) r.physical r.static known backing valid
    (specification_prefix_valid sources valid .packageBody) state framed scope (Nat.le_trans first (Nat.le_max_right _ _)) info

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageUnit
end
