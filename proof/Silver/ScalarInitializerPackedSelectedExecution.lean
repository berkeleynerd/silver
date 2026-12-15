module

public import Silver.PackageBindingsCompletionFacts
public import Silver.ScalarInitializerMainSelectedBody
public import Silver.ScalarInitializerPackedExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions
open ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames

/-- The native package header imports the completed public scalar frame and
the complete package routine prefix before Main's first source declaration. -/
def packedHeaderCursor (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) (prior : Prefix) : MainWalk.Cursor :=
  let header := packageHeader (bodyHelpers other) sources exports info
  ⟨header, importedFacts header, prior, .empty⟩

attribute [local irreducible] fromHeader packageArguments packageHeader mainScan PackageMain.invoke

noncomputable abbrev PackedReading (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) (prior : Prefix) (library : RoutineLibrary) :=
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers other) sources exports info
  let start := packageBody sources read
  SelectedBody file info (packedHeaderCursor other sources exports info prior)
    (packageArguments (bodyHelpers other) sources exports info) (freshStores (publicValues exports)) library
    start (mainScan file .application start info)

/-- Every invocation of the accepted packed wrapper uses one declaration
path, local routine table, body and ordered Main inventory. The selected
Main extends the same complete package prefix used by the wrapper. -/
theorem packedSelectedExecution (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    {reader : BooleanElaboration.Native.Reader} {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (framed : ReaderFrame (textOf sources) specification.exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = []) (previous : PackageNative.PrefixFacts info prior library)
    (ambient : ApplicationNative.Locals)
    (accepted : (PackageMain.invoke (packedCalls other sources specification.exports info) ambient sources specification.exports info).accepted = true) :
    let file := OriginalFile.packed sources .mainBody
    let read := packageDeclarations (bodyHelpers other) sources specification.exports info
    let start := packageBody sources read
    let calls := packedCalls other sources specification.exports info
    let out := mainScan file .application start info
    PackageMain.entered calls sources specification.exports info = start.state ∧
      PackageMain.scanned calls (textOf sources) info (PackageMain.entered calls sources specification.exports info) = out ∧
      PackageMain.Completed calls file.prefixBytes info (mainDeclaration calls.helpers sources info) start.state (packageIOLoaded (bodyHelpers other) sources info) out (PackageMain.invoke calls ambient sources specification.exports info) ∧
      ∃ main : PackedReading other sources specification.exports info prior library, PackageNative.PrefixFacts info main.final.functions library := by
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers other) sources specification.exports info
  let start := packageBody sources read
  let out := mainScan file .application start info
  let body := packedTail other sources specification.exports info
  have scanEq : body file.prefixBytes (contextOf start) (applicationOf (bodyOf start)) .endOnly true
      (mainCatalog start.state info) start.state.procedures = out := by
    unfold out mainScan body packedTail
    rfl
  obtain ⟨entry, scan, finished, positive⟩ := acceptedPackageFrame other valid body specification.exports info
    (specificationArgumentAbsent specified) ambient accepted
  rw [scanEq] at scan finished
  have ok : out.scan.position ≠ 0 := fixedAfter_nonzero (fixedAfter_nonzero (fixedAfter_nonzero finished.ended))
  have reached : completed out.scan.facts.path = true := finished.path
  have metadata := PackageBindings.completeMetadata_valid complete
  have earlier := metadata_states_before_main metadata
  rw [units] at earlier
  obtain ⟨_, _, _, _, path, fit, prefixReady⟩ :=
    selectPackageDeclarations (bodyHelpers other) valid specified framed typed complete locals previous positive
  obtain ⟨main, _, finalEq, _, _⟩ := selectBody path fit valid typed (info.stateSchema_valid typed metadata) earlier
    library previous.members previous.typed previous.localOn previous.validProcedures previous.procedureSlots
    .application read.control.assignedInFunctions false ok reached finished.quiet
  exact ⟨entry, scan, finished, main, finalEq.symm ▸ prefixReady⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
