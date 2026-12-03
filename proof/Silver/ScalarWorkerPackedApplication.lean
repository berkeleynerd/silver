module

public import Silver.ScalarWorkerPackedOuter
public import Silver.ScalarWorkerPackageUnit
public import Silver.ScalarWorkerPackageSpecification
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
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage)
    (admit : PackageGlobals.BooleanReader := booleanInitializerAfter) : Native.Callees :=
  let base := PackedOuter.withReaders
    (PackedNative.callees lib.outer lib.base lib.units lib.readers.static.condition sources represented storage)
    (fun text exports info => PackageUnit.read lib.readers.physical.toPhysicalWorkers (lib.outer.install lib.base)
      lib.readers.static.condition sources represented storage backing text exports info admit)
    (fun bundle exports info => PackageMain.invoke
      (packedMainCalls lib.readers.physical.toPhysicalWorkers lib.base.main bundle exports info)
      storage.main bundle exports info)
  let object := PackageSpecification.object lib.readers.physical.toPhysicalWorkers lib.readers.static.condition
    backing admit
  {base with packageSpecification := PackageSpecification.read lib.readers.physical.toPhysicalWorkers lib.readers.static.condition object storage}

private theorem state (storage : WrapperStorage) (text : Source) (frame : ParserState) :
    PackedNative.validState storage text frame = ApplicationPackageFrames.stateValid text frame :=
  ApplicationPackageFrames.ValidityNative.validState_meaning _

attribute [local irreducible] PackageUnit.read PackedNative.unit PackedNative.specification PackageMain.invoke

/-- Substitute both callbacks only on their reached native domains. This
compares the complete outer result even when Unit, Main or a footer rejects;
no successful Main or whole-application outcome is an input premise. -/
private theorem analyze_with (lib : SourceLibraries) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable)
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage) (admit : PackageGlobals.BooleanReader)
    (specRead : let sources := locals .bundle "sources"
      let reader := lib.readers.static.condition
      ∀ (_ : sources.Valid), PackageSpecification.read lib.readers.physical.toPhysicalWorkers reader
          (PackageSpecification.object lib.readers.physical.toPhysicalWorkers reader backing admit) storage
          (sources.prefix .packageSpecification) {units := sources.units} =
        readSpecification reader (sources.prefix .packageSpecification) {units := sources.units})
    (unitRead : let sources := locals .bundle "sources"
      let reader := lib.readers.static.condition
      let imports := lib.outer.install lib.base
      let spec := readSpecification reader (sources.prefix .packageSpecification) {units := sources.units}
      ∀ (valid : sources.Valid), spec.exports.position ≠ 0 →
        ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true →
        PackageUnit.read lib.readers.physical.toPhysicalWorkers imports reader sources valid.1 storage backing
          (sources.prefix .packageBody) spec.exports spec.info admit =
          PackedNative.unit imports reader sources valid.1 storage (sources.prefix .packageBody) spec.exports spec.info) :
    let sources := locals .bundle "sources"
    Native.analyzeBody.eval (callees lib sources represented storage backing admit) locals =
      Native.analyzeBody.eval
        (PackedNative.callees lib.outer lib.base lib.units lib.readers.static.condition sources represented storage) locals := by
  let sources := locals .bundle "sources"
  let reader := lib.readers.static.condition
  let imports := lib.outer.install lib.base
  let spec := readSpecification reader (sources.prefix .packageSpecification) {units := sources.units}
  have layout (checked : lib.units.valid sources = true) : sources.Valid := by
    rw [lib.unitSource.valid sources represented, ApplicationUnits.validBody_meaning] at checked
    exact ⟨represented, of_decide_eq_true checked⟩
  have sourcePrefix (valid : sources.Valid) (kind : UnitKind) :
      (lib.units.unitPrefix sources kind).bytes = sources.prefix kind :=
    congrArg ApplicationUnits.Native.SourceValue.bytes
      (ApplicationUnits.interpreted_prefix lib.units lib.unitSource sources valid kind)
  have specification (valid : sources.Valid) :
      PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes
        {units := sources.units} = spec := by
    rw [sourcePrefix valid .packageSpecification]
    exact PackedNative.specification_eq reader storage _ _
  dsimp only
  unfold callees
  refine (PackedOuter.replace_specification _ _ locals ?_).trans ?_
  · dsimp only
    intro checked
    change lib.units.valid sources = true at checked
    have valid := layout checked
    change PackageSpecification.read lib.readers.physical.toPhysicalWorkers reader _ storage (lib.units.unitPrefix sources .packageSpecification).bytes
        {units := sources.units} = PackedNative.specification reader storage
        (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}
    rw [sourcePrefix valid .packageSpecification]
    exact (specRead valid).trans (PackedNative.specification_eq reader storage _ _).symm
  apply PackedOuter.analyze
  · dsimp only
    intro checked _ accepted guard
    change lib.units.valid sources = true at checked
    have valid := layout checked
    change (PackedNative.specification reader storage
      (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports.position ≠ 0 at accepted
    rw [specification valid] at accepted
    change PackedNative.validState storage (lib.units.unitPrefix sources .packageBody).bytes
      (PackedNative.specification reader storage
        (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports = true at guard
    rw [sourcePrefix valid .packageBody, specification valid, state] at guard
    change PackageUnit.read lib.readers.physical.toPhysicalWorkers imports reader sources represented storage backing
        (lib.units.unitPrefix sources .packageBody).bytes
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info admit =
      PackedNative.unit imports reader sources represented storage
        (lib.units.unitPrefix sources .packageBody).bytes
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info
    rw [sourcePrefix valid .packageBody, specification valid]
    exact unitRead valid accepted guard
  · dsimp only
    intro checked _ accepted guard completed complete mainGuard
    change lib.units.valid sources = true at checked
    have valid := layout checked
    change (PackedNative.specification reader storage
      (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports.position ≠ 0 at accepted
    rw [specification valid] at accepted
    change PackedNative.validState storage (lib.units.unitPrefix sources .packageBody).bytes
      (PackedNative.specification reader storage
        (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports = true at guard
    rw [sourcePrefix valid .packageBody, specification valid, state] at guard
    let body := PackedNative.unit imports reader sources represented storage (sources.prefix .packageBody) spec.exports spec.info
    change (PackedNative.unit imports reader sources represented storage
      (lib.units.unitPrefix sources .packageBody).bytes
      (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
      (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info).accepted = true at completed
    rw [sourcePrefix valid .packageBody, specification valid] at completed
    have bodyEq : body = imports.readUnit reader (.packed sources .packageBody) (bodyLength represented)
        storage.unit (sources.prefix .packageBody) spec.exports spec.info :=
      PackedNative.unit_eq imports reader sources represented storage storage.unit _ _ _
    obtain ⟨fuel, ran⟩ := unit_history_input imports reader (.packed sources .packageBody)
      (bodyLength represented) storage.unit (sources.prefix .packageBody) spec.exports spec.info
    rw [← bodyEq] at ran
    obtain ⟨history⟩ := ExpressionFunctions.PackageNative.original_unit_history reader
      (expression (.packed sources .packageBody))
      (Occurrence.Mixed.ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody)
        (bodyLength represented) reader imports.cells imports.ordinary)
      sources valid rfl accepted ran completed
    change PackageBindings.Native.modelCalls.completeMetadata
      (ApplicationPackageNames.metadataText (sources.pool.take sources.used))
      (PackedNative.unit imports reader sources represented storage
        (lib.units.unitPrefix sources .packageBody).bytes
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info).info = true at complete
    rw [sourcePrefix valid .packageBody, specification valid] at complete
    change PackedNative.validState storage (sources.pool.take sources.used)
      (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports = true at mainGuard
    rw [specification valid, state] at mainGuard
    have typed := (history.physical_frames valid rfl accepted guard complete).1
    obtain ⟨prior, library, ready, empty⟩ := history.physical_prefix valid rfl accepted guard complete
    have specTyped := readSpecification_typed reader
      (specification_prefix_valid sources valid .packageSpecification)
      {units := sources.units} (specification_seed_typed sources represented)
    have framed : ReaderFrame (textOf sources) spec.exports :=
      ⟨specTyped.2.typed, mainGuard⟩
    change PackageMain.invoke
      (packedMainCalls lib.readers.physical.toPhysicalWorkers lib.base.main sources
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
        (PackedNative.unit imports reader sources represented storage
          (lib.units.unitPrefix sources .packageBody).bytes
          (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
          (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info).info)
      storage.main sources
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
        (PackedNative.unit imports reader sources represented storage
          (lib.units.unitPrefix sources .packageBody).bytes
          (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
          (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info).info =
      PackageMain.invoke
        (MainPhysical.packedCalls lib.base.main sources
          (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
          (PackedNative.unit imports reader sources represented storage
            (lib.units.unitPrefix sources .packageBody).bytes
            (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
            (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info).info)
        storage.main sources
          (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
          (PackedNative.unit imports reader sources represented storage
            (lib.units.unitPrefix sources .packageBody).bytes
            (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
            (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info).info
    rw [sourcePrefix valid .packageBody, specification valid]
    exact packed_main_invoke (sources := sources) (reader := reader) (specification := spec)
      (info := body.info) (prior := prior) (library := library) lib.readers.physical lib.base.main valid rfl framed
      history.final_units typed complete empty ready storage.main

theorem analyze (lib : SourceLibraries) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable)
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage) :
    let sources := locals .bundle "sources"
    Native.analyzeBody.eval (callees lib sources represented storage backing) locals =
      Native.analyzeBody.eval
        (PackedNative.callees lib.outer lib.base lib.units lib.readers.static.condition sources represented storage) locals := by
  apply analyze_with lib locals represented storage backing booleanInitializerAfter
  · dsimp only
    intro valid
    exact PackageSpecification.integer_equal lib.readers.physical lib.readers.static.condition storage backing
      (specification_prefix_valid _ valid .packageSpecification) _
  · dsimp only
    intro valid accepted guard
    exact PackageUnit.equal lib.readers (lib.outer.install lib.base) lib.readers.static.condition _ valid storage backing rfl accepted guard

/-- The same fixed worker services package-global conditions in the public
specification and the private-state body. This comparison observes complete
application results at the original wrapper's reached guards. -/
theorem selected_analyze (lib : SourceLibraries) (known : PackageGlobals.ConditionAgreement lib.readers.physical)
    (locals : ApplicationNative.Locals) (represented : (locals .bundle "sources").Representable)
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage) :
    let sources := locals .bundle "sources"
    Native.analyzeBody.eval (callees lib sources represented storage backing (PackageGlobals.flag lib.readers.physical.toPhysicalWorkers backing)) locals =
      Native.analyzeBody.eval
        (PackedNative.callees lib.outer lib.base lib.units lib.readers.static.condition sources represented storage) locals := by
  apply analyze_with lib locals represented storage backing
  · dsimp only
    intro valid
    exact PackageSpecification.selected_equal lib.readers.physical lib.readers.static known _ valid storage backing _
  · dsimp only
    intro valid accepted guard
    exact PackageUnit.selected_equal lib.readers (lib.outer.install lib.base) known _ valid storage backing rfl accepted guard

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackedApplication
end
