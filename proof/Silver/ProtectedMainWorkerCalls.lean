module

public import Silver.ProtectedMainPackage
public import Silver.ProtectedMainWorkers
public import Silver.ProtectedMainWorkerDeclarations
public import Silver.ScalarWorkerPackedReplay

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed Packages ExpressionFunctions MainWalk ConditionNative.Reached
open ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames
open ProtectedObjects

abbrev CurrentPackedDeclarations := Source → ParserState → Bool → PackageBindings.Metadata → ParserState

noncomputable def currentPackedStart (declarations : CurrentPackedDeclarations) (other : ApplicationPackageMain.Calls)
    (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : ScanResult :=
  let helpers := DeclarationLibraries.model (bodyHelpers other)
  let text := textOf sources
  let arg := PackageMain.argumentFrame (CurrentMain.calls other sources exports info) sources exports info
  let state := declarations text arg (decide (arg.dynamicFirst ≠ 0)) info
  let frame := {state with position := helpers.takeToken text state.position (.word "begin")}
  ⟨frame, frame.assignedInFunctions, false⟩

noncomputable def currentPackedCalls (w : PhysicalWorkers) (declarations : CurrentPackedDeclarations)
    (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) : PackageMain.Calls where
  helpers := DeclarationLibraries.model (bodyHelpers other)
  readDeclarations := declarations
  applicationTail := statementTail w .application (.packed sources .mainBody)
    (Adapter.contextOf (currentPackedStart declarations other sources exports info))

attribute [local irreducible] fromHeader packageDeclarations statementTail fullStatementTail

theorem current_packed_scan (lib : PhysicalLibrary) (other : ApplicationPackageMain.Calls)
    {sources : ApplicationUnits.Bundle} (valid : sources.Valid) {exports : ParserState}
    (known : Specification.Exports exports) (framed : ReaderFrame (textOf sources) exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (prefixReady : PackageNative.PrefixFacts info prior library)
    (declared : (packageDeclarations other sources exports info).control.position ≠ 0) :
    let file := OriginalFile.packed sources .mainBody
    let start := packageBody sources (packageDeclarations other sources exports info)
    mainScan lib.toPhysicalWorkers file .application start info = fullMainScan file start info := by
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations other sources exports info
  let start := packageBody sources read
  obtain ⟨_, _, _, _, _, began, _⟩ :=
    CurrentMain.sourceDeclarations other valid known framed typed complete locals prefixReady [] declared
  have earlier := metadata_states_before_main (PackageBindings.completeMetadata_valid complete)
  rw [units] at earlier
  have frame : StatementFrame file start info := began.statementFrame typed earlier read.control.assignedInFunctions false
  exact frame.fullWorkerScan lib valid ((packedText valid) ▸ textOf_valid valid)
    (Nat.le_of_eq (PackageBindings.completeMetadata_count complete)) (completed_function_writes complete)

/-- Both current callbacks receive the exact native declaration result and
begin frame. The complete Main result agrees on success and rejection. -/
theorem current_packed_main_calls (lib : PhysicalLibrary) (declarations : CurrentPackedDeclarations)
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
    PackageMain.invoke (currentPackedCalls lib.toPhysicalWorkers declarations other sources exports info) ambient sources exports info =
      PackageMain.invoke (CurrentMain.calls other sources exports info) ambient sources exports info := by
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers other) sources exports info
  let start := packageBody sources read
  let actual := currentPackedCalls lib.toPhysicalWorkers declarations other sources exports info
  let original := CurrentMain.calls other sources exports info
  let helpers := DeclarationLibraries.model (bodyHelpers other)
  apply packed_invocation actual original rfl sources exports info ambient
  · exact declaration
  · intro arg started
    have state : PackageMain.entered original sources exports info = start.state :=
      entered_eq (bodyHelpers other) valid (CurrentMain.tail other sources exports info) exports info known.dynamicFirst arg
    have physical : (currentPackedStart declarations other sources exports info).state = start.state :=
      (congrArg (fun s : ParserState => {s with position := helpers.takeToken (textOf sources) s.position (.word "begin")})
        (declaration arg)).trans state
    have whole : currentPackedStart declarations other sources exports info = start :=
      congrArg (fun s : ParserState => (⟨s, s.assignedInFunctions, false⟩ : ScanResult)) physical
    have positive : read.control.position ≠ 0 := by
      rw [state] at started
      exact fixedAfter_nonzero (text := file.prefixBytes) (spelling := "begin") (word := true) started
    have main := current_packed_scan lib (bodyHelpers other) valid known framed units typed complete locals prefixReady positive
    rw [state]
    change statementTail lib.toPhysicalWorkers .application file
      (Adapter.contextOf (currentPackedStart declarations other sources exports info))
      (textOf sources) (contextOf start) (applicationOf (bodyOf start)) .endOnly true
      (mainCatalog start.state info) start.state.procedures =
      fullStatementTail file (Adapter.contextOf start) (textOf sources) (contextOf start)
        (applicationOf (bodyOf start)) .endOnly true (mainCatalog start.state info) start.state.procedures
    rw [whole, ← packedText valid]
    exact main

noncomputable def currentPackedDeclarations (w : PhysicalWorkers) (sources : ApplicationUnits.Bundle) : CurrentPackedDeclarations :=
  fun text state arguments info =>
    (readDeclarations w (closedBody w) (CatalogOperands.fileAt (.packed sources .mainBody) text)
      ⟨state, (importedFacts state).cells⟩ arguments info).control

noncomputable def currentPackedMainCalls (w : PhysicalWorkers) (other : ApplicationPackageMain.Calls)
    (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : PackageMain.Calls :=
  currentPackedCalls w (currentPackedDeclarations w sources) other sources exports info

/-- The public Current Main uses actual declaration and full statement workers;
neither callback is an assumed equality for arbitrary parser frames. -/
theorem current_packed_main_invoke (lib : PhysicalLibrary) (other : ApplicationPackageMain.Calls)
    {sources : ApplicationUnits.Bundle} (valid : sources.Valid) {exports : ParserState}
    (known : Specification.Exports exports) (framed : ReaderFrame (textOf sources) exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (prefixReady : PackageNative.PrefixFacts info prior library) (ambient : ApplicationNative.Locals) :
    PackageMain.invoke (currentPackedMainCalls lib.toPhysicalWorkers other sources exports info) ambient sources exports info =
      PackageMain.invoke (CurrentMain.calls other sources exports info) ambient sources exports info := by
  apply current_packed_main_calls lib _ other valid known framed units typed complete locals prefixReady ambient
  intro arg present
  let file : OriginalFile := .packed sources .mainBody
  have physical : CatalogOperands.fileAt file (textOf sources) = file := ite_eq_left (packedText valid).symm
  refine Eq.trans ?_ (declared_eq (bodyHelpers other) valid (CurrentMain.tail other sources exports info)
    exports info known.dynamicFirst present).symm
  unfold currentPackedDeclarations
  rw [physical]
  exact Declaration.current_packed_read lib (bodyHelpers other) (CurrentMain.tail other sources exports info)
    valid known framed typed complete locals prefixReady present

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
