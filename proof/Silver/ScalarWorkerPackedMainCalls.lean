module

public import Silver.ScalarWorkerPackedMainScanner
public import Silver.ScalarWorkerPackedReplay
public import Silver.ScalarInitializerPackedExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed Packages ExpressionFunctions MainWalk ConditionNative.Reached
open ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames

abbrev PackedDeclarations := Source → ParserState → Bool → PackageBindings.Metadata → ParserState

/-- Context_Of receives the parser state actually returned by this worker
declaration call, after its begin token. Both dynamic name offsets remain
available when the statement reader receives its erased context. -/
noncomputable def packedStart (declarations : PackedDeclarations) (other : ApplicationPackageMain.Calls)
    (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : ScanResult :=
  let helpers := DeclarationLibraries.model (bodyHelpers other)
  let text := textOf sources
  let arg := PackageMain.argumentFrame (MainPhysical.packedCalls other sources exports info) sources exports info
  let state := declarations text arg (decide (arg.dynamicFirst ≠ 0)) info
  let frame := {state with position := helpers.takeToken text state.position (.word "begin")}
  ⟨frame, frame.assignedInFunctions, false⟩

noncomputable def packedCalls (w : PhysicalWorkers) (declarations : PackedDeclarations) (other : ApplicationPackageMain.Calls)
    (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : PackageMain.Calls where
  helpers := DeclarationLibraries.model (bodyHelpers other)
  readDeclarations := declarations
  applicationTail := statementTail w .application (.packed sources .mainBody) (Adapter.contextOf (packedStart declarations other sources exports info))

attribute [local irreducible] fromHeader packageDeclarations statementTail MainPhysical.statementTail

/-- Full Main return from the two physically reached callbacks, given the
original package prefix and complete declaration result at the actual header. -/
theorem packed_main_calls (lib : PhysicalLibrary) (declarations : PackedDeclarations) (other : ApplicationPackageMain.Calls)
    {sources : ApplicationUnits.Bundle} (valid : sources.Valid) {reader : BooleanElaboration.Native.Reader}
    {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (specFrame : ReaderFrame (textOf sources) specification.exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (prefixReady : PackageNative.PrefixFacts info prior library) (ambient : ApplicationNative.Locals)
    (declaration :
      let arg := PackageMain.argumentFrame (MainPhysical.packedCalls other sources specification.exports info) sources specification.exports info
      arg.position ≠ 0 → declarations (textOf sources) arg (decide (arg.dynamicFirst ≠ 0)) info =
        PackageMain.declared (MainPhysical.packedCalls other sources specification.exports info) sources specification.exports info) :
    PackageMain.invoke (packedCalls lib.toPhysicalWorkers declarations other sources specification.exports info)
        ambient sources specification.exports info =
      PackageMain.invoke (MainPhysical.packedCalls other sources specification.exports info) ambient sources specification.exports info := by
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers other) sources specification.exports info
  let start := packageBody sources read
  let actual := packedCalls lib.toPhysicalWorkers declarations other sources specification.exports info
  let original := MainPhysical.packedCalls other sources specification.exports info
  let helpers := DeclarationLibraries.model (bodyHelpers other)
  apply packed_invocation actual original rfl sources specification.exports info ambient
  · exact declaration
  · intro arg started
    have state : PackageMain.entered original sources specification.exports info = start.state :=
      MainPhysical.entered_eq (bodyHelpers other) valid (MainPhysical.packedTail other sources specification.exports info)
        specification.exports info (specificationArgumentAbsent specified) arg
    have physical : (packedStart declarations other sources specification.exports info).state = start.state :=
      (congrArg (fun s : ParserState => {s with position := helpers.takeToken (textOf sources) s.position (.word "begin")})
        (declaration arg)).trans state
    have whole : packedStart declarations other sources specification.exports info = start :=
      congrArg (fun s : ParserState => (⟨s, s.assignedInFunctions, false⟩ : ScanResult)) physical
    have positive : read.control.position ≠ 0 := by
      rw [state] at started
      exact fixedAfter_nonzero (text := file.prefixBytes) (spelling := "begin") (word := true) started
    have main := packed_main lib (bodyHelpers other) valid specified specFrame units typed complete locals prefixReady positive
    rw [state]
    change statementTail lib.toPhysicalWorkers .application file (Adapter.contextOf (packedStart declarations other sources specification.exports info))
      (textOf sources) (contextOf start) (applicationOf (bodyOf start)) .endOnly true (mainCatalog start.state info) start.state.procedures =
      MainPhysical.statementTail .application file (Adapter.contextOf start) (textOf sources) (contextOf start)
        (applicationOf (bodyOf start)) .endOnly true (mainCatalog start.state info) start.state.procedures
    rw [whole, ← packedText valid]
    exact main

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
