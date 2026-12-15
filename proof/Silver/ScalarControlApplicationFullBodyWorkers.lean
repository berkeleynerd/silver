module

public import Silver.ScalarControlApplicationFullSourceBody

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate ApplicationPackages Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

def FullReturnedWorkers {file} (w : PhysicalWorkers) (p : OriginalBody file)
    (site : SourceSite) (after : ApplicationScan) : Prop :=
  Predicate.Native.ValidFlow (p.native site.scope) after.scan.facts ∧
    SourceTree.CheckedFrom (fullSourceStep p) (WorkerSite w p) site

/-- Every accepted full body has native worker facts at each source node.
Deterministic decoding transports that certificate to the particular block
selected by any caller, rather than choosing an independent executable. -/
theorem full_body_workers {file} (lib : PhysicalLibrary) (p : OriginalBody file) {scope before stop required}
    (valid : file.Valid) (lengths : Ordinary.PhysicalLengths p)
    (completed : scope.catalog.library.completed ≤ scope.catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup scope.catalog scope.ctx.arrayTypes)
      (p.sources.bodies scope.catalog))
    (entry : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (positive : (fullBody p scope before stop required).scan.position ≠ 0) :
    FullReturnedWorkers lib.toPhysicalWorkers p
      (.range scope before (fullBody p scope before stop required).scan.position)
      (fullBody p scope before stop required) := by
  obtain ⟨code, checked, _⟩ := full_body_source_workers lib p valid lengths completed declarations entry positive
  have result := (fullScan_result lib p ⟨.tail stop required, scope, before⟩ lengths p.layout entry positive).1
  refine ⟨result.ready.flow, ?_⟩
  intro selected source
  exact FullSourceTrace.unique checked.source source ▸ checked

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
