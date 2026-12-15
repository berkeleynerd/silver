module

public import Silver.ScalarWorkerPackedMainCalls

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed Packages ExpressionFunctions MainWalk ConditionNative.Reached
open ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames
open ProtectedObjects

noncomputable abbrev packedDeclares := currentPackedDeclarations

/-- The public packed Main uses the checked Current declaration and full
statement workers. Its source comparator is CurrentMain.calls. -/
noncomputable abbrev packedMainCalls := currentPackedMainCalls

theorem packed_main_invoke (lib : PhysicalLibrary) (other : ApplicationPackageMain.Calls)
    {sources : ApplicationUnits.Bundle} (valid : sources.Valid) {exports : ParserState}
    (known : Specification.Exports exports) (framed : ReaderFrame (textOf sources) exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (prefixReady : PackageNative.PrefixFacts info prior library) (ambient : ApplicationNative.Locals) :
    PackageMain.invoke (packedMainCalls lib.toPhysicalWorkers other sources exports info) ambient sources exports info =
      PackageMain.invoke (CurrentMain.calls other sources exports info) ambient sources exports info :=
  current_packed_main_invoke lib other valid known framed units typed complete locals prefixReady ambient

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
