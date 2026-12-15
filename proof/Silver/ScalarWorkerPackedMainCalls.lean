module

public import Silver.ScalarWorkerPackedMainScanner

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed Packages ExpressionFunctions MainWalk ConditionNative.Reached
open ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames
open ProtectedObjects

abbrev PackedDeclarations := CurrentPackedDeclarations

noncomputable abbrev packedStart := currentPackedStart

noncomputable abbrev packedCalls := currentPackedCalls

/-- Compare both reached physical callbacks with the full Current Main,
including complete rejection results and every protected branch. -/
theorem packed_main_calls (lib : PhysicalLibrary) (declarations : PackedDeclarations)
    (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    {exports : ParserState} (known : Specification.Exports exports) (framed : ReaderFrame (textOf sources) exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (prefixReady : PackageNative.PrefixFacts info prior library) (ambient : ApplicationNative.Locals)
    (declaration :
      let arg := PackageMain.argumentFrame (CurrentMain.calls other sources exports info) sources exports info
      arg.position ≠ 0 → declarations (textOf sources) arg (decide (arg.dynamicFirst ≠ 0)) info =
        PackageMain.declared (CurrentMain.calls other sources exports info) sources exports info) :
    PackageMain.invoke (packedCalls lib.toPhysicalWorkers declarations other sources exports info) ambient sources exports info =
      PackageMain.invoke (CurrentMain.calls other sources exports info) ambient sources exports info :=
  current_packed_main_calls lib declarations other valid known framed units typed complete locals prefixReady ambient declaration

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
