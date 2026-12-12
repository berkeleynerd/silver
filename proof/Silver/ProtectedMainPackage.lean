module

public import Silver.ProtectedMainDeclarations
public import Silver.ProtectedMainExecution
public import Silver.ScalarInitializerPackageMainAccepted
public import Silver.ApplicationPackageMainDeclarationOrigins

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.CurrentMain
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions
open ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames
open ProtectedObjects
open ConditionNative.Reached

noncomputable def tail (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) : Tail :=
  let read := packageDeclarations (bodyHelpers other) sources exports info
  fullStatementTail (.packed sources .mainBody) (Adapter.contextOf (packageBody sources read))

/-- The Current packed Main supplies the full application reader to the
native declaration span and complete metadata footer. -/
noncomputable def calls (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) : PackageMain.Calls :=
  physicalPackageCalls (bodyHelpers other) sources (tail other sources exports info)

def headerCursor (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) (prior : Prefix) : MainWalk.Cursor :=
  let header := packageHeader (bodyHelpers other) sources exports info
  ⟨header, importedFacts header, prior, .empty⟩

noncomputable abbrev Reading (w : PhysicalWorkers) (other : ApplicationPackageMain.Calls)
    (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata)
    (prior : Prefix) (library : RoutineLibrary) :=
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers other) sources exports info
  let start := packageBody sources read
  FullSelectedBody w file info (headerCursor other sources exports info prior)
    (packageArguments (bodyHelpers other) sources exports info) (freshStores (publicValues exports)) library
    start (fullMainScan file start info)

attribute [local irreducible] fromHeader packageArguments packageHeader fullMainScan PackageMain.invoke

/-- A successful Current Main selects one complete source reading before any
process arguments are supplied. Its caller must provide the actually completed
semantic package prefix; structural metadata alone is insufficient. -/
theorem selectedExecution (physical : PhysicalLibrary) (other : ApplicationPackageMain.Calls)
    {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    {exports : ParserState} (known : Specification.Exports exports) (framed : ReaderFrame (textOf sources) exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (previous : PackageNative.PrefixFacts info prior library) (ambient : ApplicationNative.Locals)
    (accepted : (PackageMain.invoke (calls other sources exports info) ambient sources exports info).accepted = true) :
    let file := OriginalFile.packed sources .mainBody
    let read := packageDeclarations (bodyHelpers other) sources exports info
    let start := packageBody sources read
    let invoked := calls other sources exports info
    let out := fullMainScan file start info
    PackageMain.entered invoked sources exports info = start.state ∧
      PackageMain.scanned invoked (textOf sources) info (PackageMain.entered invoked sources exports info) = out ∧
      PackageMain.Completed invoked file.prefixBytes info (mainDeclaration invoked.helpers sources info) start.state (packageIOLoaded (bodyHelpers other) sources info) out
        (PackageMain.invoke invoked ambient sources exports info) ∧
      ∃ main : Reading physical.toPhysicalWorkers other sources exports info prior library,
        PackageNative.PrefixFacts info main.final.functions library := by
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers other) sources exports info
  let start := packageBody sources read
  let out := fullMainScan file start info
  let body := tail other sources exports info
  have scanEq : body file.prefixBytes (contextOf start) (applicationOf (bodyOf start)) .endOnly true
      (mainCatalog start.state info) start.state.procedures = out := by
    unfold out fullMainScan body tail
    rfl
  obtain ⟨entry, scan, finished, positive⟩ := acceptedPackageFrame other valid body exports info known.dynamicFirst ambient accepted
  rw [scanEq] at scan finished
  have ok : out.scan.position ≠ 0 := fixedAfter_nonzero (fixedAfter_nonzero (fixedAfter_nonzero finished.ended))
  have reached : completed out.scan.facts.path = true := finished.path
  have metadata := PackageBindings.completeMetadata_valid complete
  have earlier := metadata_states_before_main metadata
  rw [units] at earlier
  obtain ⟨_, _, _, _, path, fit, prefixReady⟩ :=
    selectDeclarations (bodyHelpers other) valid known framed typed complete locals previous positive
  have legal : Expressions.ValidText file.prefixBytes := (packedText valid) ▸ textOf_valid valid
  obtain ⟨main, _, finalEq, _, _⟩ := selectFullBody path fit physical valid legal typed
    (info.stateSchema_valid typed metadata) (Nat.le_of_eq (PackageBindings.completeMetadata_count complete))
    (completed_function_writes complete) earlier library previous.members previous.typed previous.localOn
    previous.validProcedures previous.procedureSlots read.control.assignedInFunctions false ok reached finished.quiet
  exact ⟨entry, scan, finished, main, finalEq.symm ▸ prefixReady⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.CurrentMain
