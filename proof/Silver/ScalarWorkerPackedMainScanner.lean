module

public import Silver.ProtectedMainWorkerCalls

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed Packages ExpressionFunctions MainWalk ConditionNative.Reached
open ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames
open ProtectedObjects

/-- The packed scanner observes the full Current Main at its actual reached
frame. Structural exports are supplied by either accepted specification route. -/
theorem packed_main (lib : PhysicalLibrary) (outer : ApplicationPackageMain.Calls)
    {sources : ApplicationUnits.Bundle} (valid : sources.Valid) {exports : ParserState}
    (known : Specification.Exports exports) (framed : ReaderFrame (textOf sources) exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (prefixReady : PackageNative.PrefixFacts info prior library)
    (declared : (packageDeclarations outer sources exports info).control.position ≠ 0) :
    let file := OriginalFile.packed sources .mainBody
    let start := packageBody sources (packageDeclarations outer sources exports info)
    mainScan lib.toPhysicalWorkers file .application start info = fullMainScan file start info :=
  current_packed_scan lib outer valid known framed units typed complete locals prefixReady declared

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
