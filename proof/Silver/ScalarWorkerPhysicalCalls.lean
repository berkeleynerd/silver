module

public import Silver.ScalarWorkerPhysicalReader
public import Silver.StaticTaskPhysicalCalls

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
open Compose ApplicationUnits ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageSourceBridge (WrapperStorage)
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open MainPhysical.Application MainPhysical.WorkerScanner
open PackageCompletion (ObjectStorage)
open StaticTasks.InspectNative (physicalStep)

variable {sources : Bundle}

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Compare all updates to the in-out arguments, including the result of
a rejected protected declaration, operation or closing identifier. -/
theorem body_eq (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage)
    (s : Admission.Start (lib.context ambient storage) sources) {outer}
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) s.frame = true)
    (started : startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info =
      .continued outer) :
    BodyFrame.Native.implementation.eval (physicalStep lib backing sources s.valid.1)
      (lib.units.unitPrefix sources .packageBody).bytes outer.globals outer.info =
    BodyFrame.readBody s.step (sources.prefix .packageBody) outer.globals outer.info := by
  rw [original lib.units lib.unitSource s.valid, BodyFrame.Native.body_equation]
  let imports := lib.outer.install lib.base
  have size := specification_prefix_valid sources s.valid .packageBody
  exact MainPhysical.WorkerScanner.PackageUnit.protected_equal (file := .packed sources .packageBody)
    (length := bodyLength s.valid.1) (reader := lib.readers.static.condition) (cells := imports.cells)
    (globals := outer.globals) (info := outer.info) lib.readers.physical.toPhysicalWorkers
    backing imports.ordinary size
    (fun _ _ prior => PackageCompletion.equal lib.readers backing imports.ordinary s.valid size prior)
    (fun _ _ entry => (entry_domains s guard started entry).2)

/-- The ordinary helper is read using exactly the same completion
workers, source prefix, physical backing and caller storage as the
protected pass. Its result need not have a nonzero position. -/
theorem ordinary_eq (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage)
    (s : Admission.Start (lib.context ambient storage) sources) {outer result}
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) s.frame = true)
    (started : startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info =
      .continued outer)
    (read : BodyFrame.readBody s.step (sources.prefix .packageBody) outer.globals outer.info = result)
    (live : result.globals.position ≠ 0) :
    (physicalStep lib backing sources s.valid.1).read (lib.units.unitPrefix sources .packageBody).bytes
      result.globals result.info =
    Completion.run (MainPhysical.expression (.packed sources .packageBody)) s.calls
      (sources.prefix .packageBody) result.globals result.info := by
  rw [original lib.units lib.unitSource s.valid]
  let imports := lib.outer.install lib.base
  exact PackageCompletion.equal (file := .packed sources .packageBody) (length := bodyLength s.valid.1)
    (reader := lib.readers.static.condition) (cells := imports.cells) lib.readers backing imports.ordinary
    s.valid (specification_prefix_valid sources s.valid .packageBody)
    (ordinary_domain s guard started read live)

end Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
