module

public import Silver.ScalarControlApplicationFullBodyWorkers
public import Silver.ScalarControlApplicationFullRebinding
public import Silver.ScalarWorkerPackedBodyFamily
public import Silver.ScalarExecutableFullBodySource
public import Silver.ScalarExecutableFullBlockBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ApplicationPackages ExpressionFunctions ControlBlocks
open ConditionNative.Reached

/-- Main's complete application tail uses the actual protected wrapper at
each basic leaf, with the original physical file and declaration catalogue. -/
noncomputable def fullStatementTail (invocation : OriginalFile) (root : Predicate.Native.Context)
    (text : Source) (c : ParseContext) (input : ApplicationScan) (stop : BodyStop) (required : Bool)
    (catalog : Visibility.Catalog) (procedures : ProcedureBindings.Metadata) : ApplicationScan :=
  let file := CatalogOperands.fileAt invocation text
  let p := statementMachine file root (fun cat => CatalogDeclarations.lookup cat c.arrayTypes)
  ControlNative.Application.fullBody p ⟨text, c, catalog, procedures⟩ input stop required

noncomputable def fullMainScan (file : OriginalFile) (start : ScanResult) (info : PackageBindings.Metadata) : ApplicationScan :=
  fullStatementTail file (Adapter.contextOf start) file.prefixBytes (contextOf start) (applicationOf (bodyOf start))
    .endOnly true (mainCatalog start.state info) start.state.procedures

/-- One Main block carries the same deterministic full source tree, native
worker certificates and semantic composition. -/
structure FullBlockAt (w : PhysicalWorkers) (file : OriginalFile) (start : ScanResult) (info : PackageBindings.Metadata)
    (env : Statements.Environment) (after : ApplicationScan) (code : Block) : Prop where
  anchored : let scope := statementScope file start info
    let tables := ControlNative.Ordinary.atCatalog (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
      scope.catalog (env.functions.bodies (initialState info.stateSchema))
    ControlNative.Application.FullCheckedSourceTrace w (statementMachine file (Adapter.contextOf start) tables)
      scope (applicationOf (bodyOf start)) after code
  source : Full.Composition file (contextOf start) (mainCatalog start.state info)
    (env.functions.bodies (initialState info.stateSchema)) localLayout
    (initializerLengths file.prefixBytes (contextOf start)) (applicationOf (bodyOf start)) code after
  masks : ControlNative.Application.FullMaskTrace file (contextOf start) (mainCatalog start.state info)
    (env.functions.bodies (initialState info.stateSchema)) (initializerLengths file.prefixBytes)
    (ControlNative.Application.masks (applicationOf (bodyOf start))) code (ControlNative.Application.masks after)
  sites : let scope := statementScope file start info
    let tables := ControlNative.Ordinary.atCatalog (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
      scope.catalog (env.functions.bodies (initialState info.stateSchema))
    ProtectedObjects.Locking.Sites file (statementMachine file (Adapter.contextOf start) tables).sources
      (mainCatalog start.state info) (applicationOf (bodyOf start)).acquiresProtected code after.acquiresProtected
  binders : code.LocalBinders localLayout
  calls : code.CallsMatch env
  readers : Statements.ReaderFacts file (contextOf start) (mainCatalog start.state info)
    (env.functions.bodies (initialState info.stateSchema)) (initializerLengths file.prefixBytes (contextOf start))

theorem FullBlockAt.unique {w file start info env after a b}
    (one : FullBlockAt w file start info env after a) (two : FullBlockAt w file start info env after b) : a = b :=
  ControlNative.Application.FullSourceTrace.unique one.anchored.source two.anchored.source

/-- Every native entry fact is derived from the reached Main declaration
frame and its actual function catalogue. -/
theorem StatementFrame.fullEntry {file start info} (frame : StatementFrame file start info)
    (physical : PhysicalLibrary) (valid : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (complete : info.completed ≤ info.routines.length)
    (writes : ApplicationPackageDeclarations.CompletedFunctionWrites info)
    (tables : Visibility.Catalog → Bodies)
    (declared : SameDeclarations (CatalogDeclarations.lookup (mainCatalog start.state info) (contextOf start).arrayTypes)
      (tables (mainCatalog start.state info))) :
    ControlNative.Application.PhysicalEntry physical.toPhysicalWorkers
      (statementMachine file (Adapter.contextOf start) tables) (statementScope file start info)
      (applicationOf (bodyOf start)) := by
  have workers := WorkerScanner.packedBodyWorkerFamily physical (file := file) (Adapter.contextOf start)
    (mainCatalog start.state info) valid legal rfl frame.sizes frame.valid.base.functions
    frame.valid.base.2.2.2.2.2.2.2.1 complete frame.typed Visibility.FormalNamesTyped.empty writes declared
  exact ⟨frame.family tables, frame.entry valid tables, statement_prior file start info, workers,
    Adapter.context_valid _ start frame.valid, Adapter.initial_flow_valid _ start frame.valid⟩

/-- The completed callable tables and reached Main declarations construct
the full source-selected body. Protected-enabled execution is never replaced
by an ordinary fallback equality. -/
theorem AtBegin.fullBlockAt {p args initial stores read final rows checks inherited}
    (source : AtBegin p args initial stores read final rows checks inherited)
    (physical : PhysicalLibrary) (valid : p.file.Valid) (legal : Expressions.ValidText p.file.prefixBytes)
    (typed : p.library.Typed) (complete : p.library.completed ≤ p.library.routines.length)
    (writes : ApplicationPackageDeclarations.CompletedFunctionWrites p.library)
    (earlier : ∀ state ∈ p.library.states, state.name.first < p.file.first)
    (library : RoutineLibrary) (members : library.effects = ApplicationPackageCalls.completedEnvironment p.library)
    (localOn : library.environment.LocalOn library.effects) (slots : PackageNative.ProcedureSlots p.library library)
    (assigned output : Bool)
    (accepted : (fullMainScan p.file (bodyEntry p.file read assigned output) p.library).scan.position ≠ 0) :
    let start := bodyEntry p.file read assigned output
    let env : Statements.Environment := ⟨final.functions, final.procedures, library⟩
    ∃ code, FullBlockAt physical.toPhysicalWorkers p.file start p.library env (fullMainScan p.file start p.library) code := by
  let start := bodyEntry p.file read assigned output
  let scope := statementScope p.file start p.library
  let input := applicationOf (bodyOf start)
  let raw := statementMachine p.file (Adapter.contextOf start) (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
  let static := final.functions.bodies (initialState p.library.stateSchema)
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies scope.catalog static
  let machine := statementMachine p.file (Adapter.contextOf start) tables
  let after := ControlNative.Application.fullBody machine scope input .endOnly true
  obtain ⟨same, matched⟩ := source.statementTables library members localOn slots (initialState p.library.stateSchema) assigned output
  have equal : fullMainScan p.file start p.library = after := by
    unfold fullMainScan fullStatementTail
    rw [show CatalogOperands.fileAt p.file p.file.prefixBytes = p.file from ite_eq_left rfl]
    exact ControlNative.Application.fullBody_at_catalog raw scope same input .endOnly true
  have positive : after.scan.position ≠ 0 := equal ▸ accepted
  have frame := source.statementFrame typed earlier assigned output
  have selected : tables scope.catalog = static := ControlNative.Ordinary.atCatalog_selected ..
  have declared : SameDeclarations (CatalogDeclarations.lookup scope.catalog scope.ctx.arrayTypes) (tables scope.catalog) := by
    rw [selected]
    exact same
  have entry := frame.fullEntry physical valid legal complete writes tables declared
  obtain ⟨code, anchored, original⟩ := ControlNative.Application.full_body_source_workers physical machine
    valid (fun _ => rfl) complete declared entry positive
  have calls := matched.block original.traits.2.2.2
  have composed := original.source
  change Full.Composition p.file scope.ctx scope.catalog (tables scope.catalog) localLayout
    (initializerLengths p.file.prefixBytes scope.ctx) input code after at composed
  have readers : Statements.ReaderFacts p.file scope.ctx scope.catalog (tables scope.catalog)
    (initializerLengths p.file.prefixBytes scope.ctx) := (frame.entry valid tables).readers
  have masks := original.masks
  change ControlNative.Application.FullMaskTrace p.file scope.ctx scope.catalog (tables scope.catalog)
    (initializerLengths p.file.prefixBytes) (ControlNative.Application.masks input) code
    (ControlNative.Application.masks after) at masks
  rw [selected] at composed readers masks
  exact ⟨code, equal.symm ▸ (show FullBlockAt physical.toPhysicalWorkers p.file start p.library _ after code from
    ⟨anchored, composed, masks, original.sites, original.traits.2.1, calls, readers⟩)⟩

theorem FullBlockAt.execute {w file start info env after code}
    (block : FullBlockAt w file start info env after code)
    (prefixValid : env.functions.Valid info.stateSchema) (callable : ProcedureCall.Callable env info.stateSchema)
    (valid : info.stateSchema.Valid) {runtime : Statements.Runtime}
    (fit : runtime.Fits (contextOf start) localLayout info.stateSchema ((contextOf start).flow (bodyOf start).facts)) :
    let c := contextOf start
    (∃ checks, code.check c localLayout (env.functions.bodies (initialState info.stateSchema)) (c.flow (bodyOf start).facts) =
      some ⟨c.flow after.scan.facts, checks⟩ ∧ discharged checks = true) ∧
    ∃ out, code.run c env localLayout runtime = some out ∧ out.Fits c localLayout info.stateSchema (c.flow after.scan.facts) ∧
      Loops.Progress c.analysis localLayout runtime out after.scan.outputOnInvalid :=
  ⟨block.source.checked block.readers, block.source.executedWithEffects block.readers prefixValid callable block.calls valid
    (mainLayout ..) fit block.binders (fun quiet => quiet)⟩

theorem FullBlockAt.executableSites {w file start info env after code}
    (block : FullBlockAt w file start info env after code) : Executable.BlockSites file (contextOf start) code :=
  Executable.fullApplicationBodySites (fun _ => rfl) rfl block.anchored.source

end Silver.ScalarFunctions.Initializers.MainPhysical
