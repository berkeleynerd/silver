module

public import Silver.PackageBindingsCompletionFacts
public import Silver.ScalarInitializerMainRun
public import Silver.ScalarInitializerPackageMainAccepted
public import Silver.ApplicationPackageMainDeclarationOrigins

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions
open ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames

/-- Context_Of in the packed wrapper supplies the original offsets as well
as the erased control context. Every nested native call carries these offsets. -/
noncomputable def packedTail (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) : Tail :=
  let read := packageDeclarations (bodyHelpers other) sources exports info
  statementTail .application (.packed sources .mainBody) (Adapter.contextOf (packageBody sources read))

noncomputable def packedCalls (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) : PackageMain.Calls :=
  physicalPackageCalls (bodyHelpers other) sources (packedTail other sources exports info)

private theorem positiveTail (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) (text : Source) (out : ApplicationScan)
    (present : PackageMain.ending (packedCalls other sources exports info) text out ≠ 0) : out.scan.position ≠ 0 :=
  fixedAfter_nonzero (fixedAfter_nonzero (fixedAfter_nonzero present))

attribute [local irreducible] packageDeclarations packageArguments packageHeader mainScan

/-- Package_Main_At acceptance recovers the declarations and executable Main
block from the packed bytes. Each invocation uses its own imported constants,
selected process argument and initial package state. -/
theorem packedExecution (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    {reader : BooleanElaboration.Native.Reader} {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (framed : ReaderFrame (textOf sources) specification.exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = []) (previous : PackageNative.PrefixFacts info prior library)
    (raw : Arguments.Runtime.Arguments) (ambient : ApplicationNative.Locals)
    (accepted : (PackageMain.invoke (packedCalls other sources specification.exports info) ambient sources specification.exports info).accepted = true) :
    let file := OriginalFile.packed sources .mainBody
    let read := packageDeclarations (bodyHelpers other) sources specification.exports info
    let start := packageBody sources read
    let calls := packedCalls other sources specification.exports info
    let out := mainScan file .application start info
    let args := packageArguments (bodyHelpers other) sources specification.exports info
    let h := packageHeader (bodyHelpers other) sources specification.exports info
    PackageMain.entered calls sources specification.exports info = start.state ∧
      PackageMain.scanned calls (textOf sources) info (PackageMain.entered calls sources specification.exports info) = out ∧
      PackageMain.Completed calls file.prefixBytes info (mainDeclaration calls.helpers sources info) start.state (packageIOLoaded (bodyHelpers other) sources info) out (PackageMain.invoke calls ambient sources specification.exports info) ∧
      ∃ option final rows checks code stores result, ChosenArgument file.prefixBytes h args option ∧
        PackageNative.PrefixFacts info final.functions library ∧
        AtBegin (originalMain file info.stateSchema .empty {} option info) (sourceMainInputs info.stateSchema option raw)
          (importedFacts h) (freshStores (publicValues specification.exports)) read final rows checks prior.routines ∧
        Executed file start info (sourceMainInputs info.stateSchema option raw) (freshStores (publicValues specification.exports))
          rows checks ⟨final.functions, final.procedures, library⟩ out code stores result := by
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers other) sources specification.exports info
  let start := packageBody sources read
  let out := mainScan file .application start info
  let body := packedTail other sources specification.exports info
  have scanEq : body file.prefixBytes (contextOf start) (applicationOf (bodyOf start)) .endOnly true
      (mainCatalog start.state info) start.state.procedures = out := by unfold out mainScan body packedTail; rfl
  obtain ⟨entry, scan, doneBody, option, final, rows, checks, chosen, atBegin, prefixReady⟩ :=
    acceptedPackage other valid body specified framed typed complete locals previous raw ambient accepted
  rw [scanEq] at scan doneBody
  have ok : out.scan.position ≠ 0 := positiveTail other sources specification.exports info file.prefixBytes out doneBody.ended
  have reached : completed out.scan.facts.path = true := doneBody.path
  have metadata := PackageBindings.completeMetadata_valid complete
  have earlier := metadata_states_before_main metadata
  rw [units] at earlier
  obtain ⟨code, stores, result, run⟩ := atBegin.run valid typed (info.stateSchema_valid typed metadata) earlier library
    previous.members previous.typed previous.localOn previous.validProcedures previous.procedureSlots
    .application read.control.assignedInFunctions false ok reached doneBody.quiet
  exact ⟨entry, scan, doneBody, option, final, rows, checks, code, stores, result, chosen, prefixReady, atBegin, run⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
