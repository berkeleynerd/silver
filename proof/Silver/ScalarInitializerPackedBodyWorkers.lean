module

public import Silver.ScalarControlApplicationPhysicalBody
public import Silver.ScalarInitializerPackedMainHeaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence Occurrence.Mixed ApplicationPackages Packages ExpressionFunctions
open ExpressionFunctions.PackageNative ConditionNative ConditionNative.Reached ControlNative

/-- Every scope of a packed body shares its physically selected callable
catalogue. Loop-local scalar names may differ from the outer names. -/
theorem packedBodyWorkerFamily (physical : PhysicalLibrary) {file : OriginalFile} (root : Predicate.Native.Context)
    (catalog : Visibility.Catalog) (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (body : root.elaborating = false) (sizes : ∀ name ∈ root.names, name.staticLength ≤ maxSourceLength)
    (locals : FunctionBindings.ValidMetadata file.prefixBytes catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes catalog.subtypes)
    (within : catalog.library.completed ≤ catalog.library.routines.length) (typed : catalog.library.Typed)
    (writes : ApplicationPackageDeclarations.CompletedFunctionWrites catalog.library) {bodies}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog root.arrayTypes) bodies) :
    BodyWorkerFamily physical.toPhysicalWorkers file root catalog bodies := by
  intro names f
  dsimp only
  intro valid flow
  let c := {root with scalarNames := names}
  let entries := CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment catalog.library)
  have reads := bodyReaders physical (file := file) c catalog (signatureRows catalog c.arrayTypes) entries emptyFrame
    original legal valid body sizes locals subtypes within typed (signatureRows_match ..)
    (CatalogDeclarations.packageRows_summaries _) (CatalogDeclarations.physicalDeclarations catalog _ within writes) f flow
  exact bodyWorkerFrame reads (bodyDomain (file := file) (catalog := catalog) legal valid locals subtypes within typed flow) same

noncomputable def packedMainMachine (file : OriginalFile) (start : ScanResult) (info : PackageBindings.Metadata)
    (functions : Prefix) : ControlNative.Ordinary.OriginalBody file :=
  let scope := statementScope file start info
  statementMachine file (Adapter.contextOf start)
    (ControlNative.Ordinary.atCatalog (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
      scope.catalog (functions.bodies (initialState info.stateSchema)))

def Program.Reading.MainStatementWorkers {imports reader sources represented ambient answer}
    {p : Program imports reader sources represented ambient answer} (reading : p.Reading) (w : PhysicalWorkers) : Prop :=
  let file := OriginalFile.packed sources .mainBody
  let info := p.packageResult.info
  let start := packageBody sources (packageDeclarations (bodyHelpers imports.main) sources p.specification.exports info)
  let candidate := mainScan file .application start info
  let machine := packedMainMachine file start info reading.main.final.functions
  Predicate.Native.ValidFlow (Adapter.contextOf start) candidate.scan.facts ∧
    SourceTree.CheckedTrace (ControlNative.Application.sourceStep machine) (ControlNative.Application.WorkerSite w machine)
      (.range (statementScope file start info) (applicationOf (bodyOf start)) candidate.scan.position) reading.main.code

attribute [local irreducible] fromHeader MainPhysical.packageHeader packageArguments mainScan

theorem Program.Reading.mainStatementWorkers {imports reader sources represented ambient answer}
    {p : Program imports reader sources represented ambient answer} (reading : p.Reading) (r : PackedReaders) :
    reading.MainStatementWorkers r.physical.toPhysicalWorkers := by
  let info := p.packageResult.info
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers imports.main) sources p.specification.exports info
  let start := packageBody sources read
  let scope := statementScope file start info
  let first := applicationOf (bodyOf start)
  let root := Adapter.contextOf start
  let raw := statementMachine file root (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
  let static := reading.main.final.functions.bodies (initialState info.stateSchema)
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies scope.catalog static
  let machine := statementMachine file root tables
  let out := mainScan file .application start info
  have full : info.completed = info.routines.length := (of_decide_eq_true (Bool.and_eq_true_iff.mp p.complete).2).2
  have typed := p.packedCataloguesTyped.1
  have earlier := ApplicationPackageMain.metadata_states_before_main (Bool.and_eq_true_iff.mp p.complete).1
  rw [p.history.final_units] at earlier
  have began := reading.main.declarations.replay [] (reading.main.initialFit [])
  have framed : StatementFrame file start info := began.statementFrame typed earlier read.control.assignedInFunctions false
  obtain ⟨same, _⟩ := began.statementTables p.library p.checked.members p.checked.localOn (initialState info.stateSchema)
    read.control.assignedInFunctions false
  have matched : SameDeclarations (CatalogDeclarations.lookup scope.catalog scope.ctx.arrayTypes) (tables scope.catalog) := by
    rw [show tables scope.catalog = static from ControlNative.Ordinary.atCatalog_selected ..]; exact same
  have equality : out = ControlNative.Application.body machine scope first .endOnly true := by
    unfold out mainScan statementTail
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    exact ControlNative.Application.body_at_catalog raw scope same first .endOnly true
  have workers := packedBodyWorkerFamily r.physical (file := file) root scope.catalog p.valid
    (ApplicationPackageDeclarations.specification_prefix_valid sources p.valid .mainBody) rfl framed.sizes
    framed.valid.base.functions framed.valid.base.2.2.2.2.2.2.2.1 (Nat.le_of_eq full) typed (public_function_writes p).1 matched
  have entry : ControlNative.Application.PhysicalEntry r.physical.toPhysicalWorkers machine scope first :=
    ⟨framed.family tables, framed.entry p.valid tables, statement_prior file start info, workers,
      Adapter.context_valid _ start framed.valid, Adapter.initial_flow_valid _ start framed.valid⟩
  have live : out.scan.position ≠ 0 := fixedAfter_nonzero (fixedAfter_nonzero (fixedAfter_nonzero p.selected.2.2.1.ended))
  have result := ControlNative.Application.body_workers (p := machine) (stop := .endOnly) (required := true)
    r.physical (fun _ => rfl) entry (equality ▸ live)
  change Predicate.Native.ValidFlow (machine.native scope) (ControlNative.Application.body machine scope first .endOnly true).scan.facts ∧
    SourceTree.CheckedFrom (ControlNative.Application.sourceStep machine) (ControlNative.Application.WorkerSite r.physical.toPhysicalWorkers machine)
      (.range scope first (ControlNative.Application.body machine scope first .endOnly true).scan.position) at result
  rw [← equality] at result
  exact ⟨result.1, result.2 _ reading.main.original.anchored⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
