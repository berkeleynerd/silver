module

public import Silver.ScalarWorkerPackedOuter
public import Silver.ScalarWorkerPackageUnit
public import Silver.ScalarWorkerPackageSpecification
public import Silver.ScalarWorkerPackageGlobalCondition
public import Silver.ScalarWorkerPackedPublic
public import Silver.ScalarInitializerPackedImportModel

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackedApplication
open Compose ApplicationUnits ApplicationAdmission ApplicationPackageDeclarations ApplicationPackageMain
open ApplicationPackageSourceBridge (WrapperStorage)
open MainPhysical.Application

/-- Execute the package-unit and Main callbacks through the physical scalar
workers. The original wrapper still selects every source, guard and result. -/
def callees (lib : SourceLibraries) (sources : Bundle) (represented : sources.Representable)
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage) : Native.Callees :=
  let admit := PackageGlobals.flag lib.readers.physical.toPhysicalWorkers backing
  let context := lib.context storage.main storage
  let base := PackedOuter.withReaders
    (CurrentOuter.callees lib.outer lib.units storage (context.callbacks sources represented))
    (fun text exports info => PackageUnit.read lib.readers.physical.toPhysicalWorkers (lib.outer.install lib.base)
      lib.readers.static.condition sources represented storage backing text exports info admit)
    (fun bundle exports info => PackageMain.invoke
      (packedMainCalls lib.readers.physical.toPhysicalWorkers lib.base.main bundle exports info)
      storage.main bundle exports info)
  let object := PackageSpecification.object lib.readers.physical.toPhysicalWorkers lib.readers.static.condition
    backing admit
  {base with
    packageSpecification := PackageSpecification.read lib.readers.physical.toPhysicalWorkers
      lib.readers.static.condition object storage}

private theorem state (storage : WrapperStorage) (text : Source) (frame : ParserState) :
    PackedNative.validState storage text frame = ApplicationPackageFrames.stateValid text frame :=
  ApplicationPackageFrames.ValidityNative.validState_meaning _

attribute [local irreducible] PackageUnit.read Packages.ProtectedObjects.PackageReaders.readUnit
  Packages.ProtectedObjects.Specification.readPackage PackageMain.invoke Native.analyzeBody

/-- Replace the actual specification and unit workers only on the wrapper's
reached domains. Main already uses the same Current physical callback; its
source-selected semantic comparison is supplied by Current.native_reading.
Rejected specification, unit, Main and final-guard results are retained. -/
private theorem analyze_with (lib : SourceLibraries) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable)
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage)
    (specRead : let sources := locals .bundle "sources"
      let reader := lib.readers.static.condition
      ∀ (_ : sources.Valid), PackageSpecification.read lib.readers.physical.toPhysicalWorkers reader
          (PackageSpecification.object lib.readers.physical.toPhysicalWorkers reader backing
            (PackageGlobals.flag lib.readers.physical.toPhysicalWorkers backing)) storage
          (sources.prefix .packageSpecification) {units := sources.units} =
        Packages.ProtectedObjects.Specification.readPackage reader (sources.prefix .packageSpecification) {units := sources.units})
    (unitRead : let sources := locals .bundle "sources"
      let reader := lib.readers.static.condition
      let imports := lib.outer.install lib.base
      let spec := Packages.ProtectedObjects.Specification.readPackage reader (sources.prefix .packageSpecification) {units := sources.units}
      ∀ (valid : sources.Valid), spec.exports.position ≠ 0 →
        ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true →
        PackageUnit.read lib.readers.physical.toPhysicalWorkers imports reader sources valid.1 storage backing
          (sources.prefix .packageBody) spec.exports spec.info (PackageGlobals.flag lib.readers.physical.toPhysicalWorkers backing) =
          Packages.ProtectedObjects.PackageReaders.readUnit (.packed sources .packageBody) (bodyLength valid.1) reader
            imports.cells imports.ordinary storage.unit (sources.prefix .packageBody) spec.exports spec.info) :
    let sources := locals .bundle "sources"
    Native.analyzeBody.eval (callees lib sources represented storage backing) locals =
      Native.analyzeBody.eval (Native.modelCallees ((lib.context locals storage).callbacks sources represented)) locals := by
  let admit := PackageGlobals.flag lib.readers.physical.toPhysicalWorkers backing
  let sources := locals .bundle "sources"
  let reader := lib.readers.static.condition
  let imports := lib.outer.install lib.base
  let callbacks := (lib.context locals storage).callbacks sources represented
  let baseline := CurrentOuter.callees lib.outer lib.units storage callbacks
  let spec := Packages.ProtectedObjects.Specification.readPackage reader (sources.prefix .packageSpecification) {units := sources.units}
  have layout (checked : lib.units.valid sources = true) : sources.Valid := by
    rw [lib.unitSource.valid sources represented, ApplicationUnits.validBody_meaning] at checked
    exact ⟨represented, of_decide_eq_true checked⟩
  have sourcePrefix (valid : sources.Valid) (kind : UnitKind) :
      (lib.units.unitPrefix sources kind).bytes = sources.prefix kind :=
    congrArg ApplicationUnits.Native.SourceValue.bytes
      (ApplicationUnits.interpreted_prefix lib.units lib.unitSource sources valid kind)
  have comparison : Native.analyzeBody.eval (callees lib sources represented storage backing) locals =
      Native.analyzeBody.eval baseline locals := by
    unfold callees
    refine (PackedOuter.replace_specification _ _ locals ?_).trans ?_
    · dsimp only
      intro checked
      change lib.units.valid sources = true at checked
      have valid := layout checked
      change PackageSpecification.read lib.readers.physical.toPhysicalWorkers reader _ storage
          (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units} =
        Packages.ProtectedObjects.Specification.readPackage reader
          (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}
      rw [sourcePrefix valid .packageSpecification]
      exact specRead valid
    apply PackedOuter.analyze
    · dsimp only
      intro checked _ accepted guard
      change lib.units.valid sources = true at checked
      have valid := layout checked
      change (Packages.ProtectedObjects.Specification.readPackage reader
        (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports.position ≠ 0 at accepted
      rw [sourcePrefix valid .packageSpecification] at accepted
      change PackedNative.validState storage (lib.units.unitPrefix sources .packageBody).bytes
        (Packages.ProtectedObjects.Specification.readPackage reader
          (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports = true at guard
      rw [sourcePrefix valid .packageBody, sourcePrefix valid .packageSpecification, state] at guard
      change PackageUnit.read lib.readers.physical.toPhysicalWorkers imports reader sources represented storage backing
          (lib.units.unitPrefix sources .packageBody).bytes
          (Packages.ProtectedObjects.Specification.readPackage reader (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
          (Packages.ProtectedObjects.Specification.readPackage reader (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info admit =
        Packages.ProtectedObjects.PackageReaders.readUnit (.packed sources .packageBody) (bodyLength represented) reader
          imports.cells imports.ordinary storage.unit (lib.units.unitPrefix sources .packageBody).bytes
          (Packages.ProtectedObjects.Specification.readPackage reader (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
          (Packages.ProtectedObjects.Specification.readPackage reader (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info
      rw [sourcePrefix valid .packageBody, sourcePrefix valid .packageSpecification]
      exact unitRead valid accepted guard
    · intros
      rfl
  exact comparison.trans (CurrentOuter.analyze lib.outer lib.units lib.unitSource storage callbacks
    rfl rfl rfl locals represented)

/-- Both physical scalar value workers and the full protected/ordinary unit
completion agree with the same Current callbacks for the complete native result. -/
theorem analyze (lib : SourceLibraries)
    (locals : ApplicationNative.Locals) (represented : (locals .bundle "sources").Representable)
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage) :
    let sources := locals .bundle "sources"
    Native.analyzeBody.eval (callees lib sources represented storage backing) locals =
      Native.analyzeBody.eval (Native.modelCallees ((lib.context locals storage).callbacks sources represented)) locals := by
  have known : PackageGlobals.ConditionAgreement lib.readers.physical :=
    @PackageGlobals.observed_condition lib.readers.physical
  apply analyze_with lib locals represented storage backing
  · dsimp only
    intro valid
    exact PackageSpecification.selected_equal lib.readers.physical lib.readers.static known _ valid storage backing _
  · dsimp only
    intro valid accepted guard
    exact PackageUnit.selected_equal lib.readers (lib.outer.install lib.base) known _ valid storage backing rfl accepted guard

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackedApplication
end
