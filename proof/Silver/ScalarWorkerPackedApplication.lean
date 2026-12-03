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
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage) : Native.Callees :=
  let base := PackedOuter.withReaders
    (PackedNative.callees lib.outer lib.base lib.units lib.readers.static.condition sources represented storage)
    (PackageUnit.read lib.readers.physical.toPhysicalWorkers (lib.outer.install lib.base)
      lib.readers.static.condition sources represented storage backing)
    (fun bundle exports info => PackageMain.invoke
      (packedMainCalls lib.readers.physical.toPhysicalWorkers lib.base.main bundle exports info)
      storage.main bundle exports info)
  let object := PackageSpecification.object lib.readers.physical.toPhysicalWorkers lib.readers.static.condition
    backing booleanInitializerAfter
  {base with packageSpecification := PackageSpecification.read lib.readers.static.condition object storage}

private theorem state (storage : WrapperStorage) (text : Source) (frame : ParserState) :
    PackedNative.validState storage text frame = ApplicationPackageFrames.stateValid text frame :=
  ApplicationPackageFrames.ValidityNative.validState_meaning _

attribute [local irreducible] PackageUnit.read PackedNative.unit PackedNative.specification PackageMain.invoke

/-- Substitute both callbacks only on their reached native domains. This
compares the complete outer result even when Unit, Main or a footer rejects;
no successful Main or whole-application outcome is an input premise. -/
theorem analyze (lib : SourceLibraries) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable)
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage) :
    let sources := locals .bundle "sources"
    Native.analyzeBody.eval (callees lib sources represented storage backing) locals =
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
    change PackageSpecification.read reader _ storage (lib.units.unitPrefix sources .packageSpecification).bytes
        {units := sources.units} = PackedNative.specification reader storage
        (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}
    rw [sourcePrefix valid .packageSpecification]
    exact (PackageSpecification.integer_equal lib.readers.physical reader storage backing
      (specification_prefix_valid sources valid .packageSpecification) _).trans
        (PackedNative.specification_eq reader storage _ _).symm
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
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info =
      PackedNative.unit imports reader sources represented storage
        (lib.units.unitPrefix sources .packageBody).bytes
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).exports
        (PackedNative.specification reader storage (lib.units.unitPrefix sources .packageSpecification).bytes {units := sources.units}).info
    rw [sourcePrefix valid .packageBody, specification valid]
    exact PackageUnit.equal (spec := spec) lib.readers imports reader sources valid storage backing rfl accepted guard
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

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackedApplication
end
