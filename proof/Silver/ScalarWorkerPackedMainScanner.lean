module

public import Silver.ScalarWorkerMainCalls
public import Silver.ScalarWorkerPackedBodyFamily
public import Silver.ScalarInitializerPackageMainAccepted
public import Silver.ApplicationPackageMainDeclarationOrigins

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed Packages ExpressionFunctions MainWalk ConditionNative.Reached
open ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames

private theorem packed_frame_scan (lib : PhysicalLibrary) {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    (start : ScanResult) (info : PackageBindings.Metadata)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    (framed : StatementFrame (.packed sources .mainBody) start info) :
    mainScan lib.toPhysicalWorkers (.packed sources .mainBody) .application start info =
      MainPhysical.mainScan (.packed sources .mainBody) .application start info := by
  let file := OriginalFile.packed sources .mainBody
  let scope := statementScope file start info
  let first := applicationOf (bodyOf start)
  let root := Adapter.contextOf start
  let tables := fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes
  let p := statementMachine file root tables
  let site : ControlNative.Application.Invocation := ⟨.tail .endOnly true, scope, first⟩
  have textEq : file.prefixBytes = textOf sources := packedText valid
  have full : info.completed = info.routines.length := (of_decide_eq_true (Bool.and_eq_true_iff.mp complete).2).2
  have workers := packedBodyWorkerFamily lib (file := file) root scope.catalog valid
    (textEq ▸ textOf_valid valid) rfl framed.sizes
    framed.valid.base.functions framed.valid.base.2.2.2.2.2.2.2.1 (Nat.le_of_eq full) framed.typed
    Visibility.FormalNamesTyped.empty (completed_function_writes complete) (bodies := tables scope.catalog) (fun _ => rfl)
  have entry : ControlNative.Application.PhysicalEntry lib.toPhysicalWorkers p scope first :=
    ⟨framed.family tables, framed.entry valid tables, statement_prior file start info, workers,
      Adapter.context_valid _ start framed.valid, Adapter.initial_flow_valid _ start framed.valid⟩
  have returned := ApplicationScanReader.read_equal lib p site (fun _ => rfl) entry
  unfold mainScan statementTail MainPhysical.mainScan MainPhysical.statementTail
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  exact returned

attribute [local irreducible] fromHeader packageDeclarations

/-- The packed main body runs after the specification, complete unit metadata
and a positive declaration prefix. They establish the input domain for every
statement return, including a failed body or footer. -/
theorem packed_main (lib : PhysicalLibrary) (outer : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle}
    (valid : sources.Valid) {reader : BooleanElaboration.Native.Reader}
    {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (specFrame : ReaderFrame (textOf sources) specification.exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (prefixReady : PackageNative.PrefixFacts info prior library)
    (declared : (packageDeclarations outer sources specification.exports info).control.position ≠ 0) :
    let file := OriginalFile.packed sources .mainBody
    let start := packageBody sources (packageDeclarations outer sources specification.exports info)
    mainScan lib.toPhysicalWorkers file .application start info = MainPhysical.mainScan file .application start info := by
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations outer sources specification.exports info
  let start := packageBody sources read
  obtain ⟨_, _, _, _, _, began, _⟩ := sourcePackage outer valid specified specFrame typed complete locals prefixReady [] declared
  have earlier := ApplicationPackageMain.metadata_states_before_main (Bool.and_eq_true_iff.mp complete).1
  rw [units] at earlier
  have framed : StatementFrame file start info := began.statementFrame typed earlier read.control.assignedInFunctions false
  exact packed_frame_scan lib valid start info complete framed

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
