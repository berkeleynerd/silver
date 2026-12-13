module

public import Silver.ProtectedOrdinaryOutputFrames
public import Silver.ProtectedMainStatements
public import Silver.ProtectedControlFootprint
public import Silver.ProtectedControlPackageShape
public import Silver.ScalarClosedRoutineNativeFrame
public import Silver.ScalarCallRoutineCatalogRepresentation

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageSourceEffects
open ApplicationPackageRoutineClosedFrames ApplicationPackageFormalStorage
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlBlocks ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Initializers EffectSummaries
open ConditionNative.Reached

/-- Every accepted Current completion supplies the original header window,
independently of the branch selected after that header. -/
theorem header_source {expression calls text globals constants} {info : Metadata}
    (prior : ActionSource.FrameSource constants info.states globals)
    (present : (Completion.run expression calls text globals info).globals.position ≠ 0) :
    ActionSource.HeaderSource text globals info := by
  let h := packageHeader text globals info
  obtain ⟨_, signed, _, framed, _⟩ := Completion.accepted_arm present
  have order := readSignature_completed_order text globals info signed
  have window : HeaderWindow globals.position h.signature.header.position
      ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders text globals
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  have states : h.signature.info.states = info.states := readSignature_states text globals info true
  obtain ⟨_, retained, added⟩ := routineFrame_tables (calls := routineFrameReaders) rfl rfl written framed
  exact ⟨signed, framed, order, window, added.position.trans retained.position, states,
    routineFrame_source rfl rfl rfl (states ▸ prior.source) window written framed,
    routineFrame_closed (calls := routineFrameReaders) rfl rfl prior.tables framed⟩

theorem current_context {file : OriginalFile} {length reader cells base state} {h : PackageHeader}
    (outside : h.inAction = false) :
    Completion.context (PackageReaders.completionCalls file length reader cells base) h state = bodyContext h state := by
  simp only [Completion.context, PackageHeader.allowsEffects, outside, Bool.not_false, Bool.and_true]
  rfl

theorem current_input {file : OriginalFile} {length reader cells base state} {h : PackageHeader}
    (outside : h.inAction = false) :
    Completion.input (PackageReaders.completionCalls file length reader cells base) h state = input h state := by
  simp only [Completion.input, PackageHeader.allowsEffects, outside, Bool.not_false, Bool.and_true]
  rfl

noncomputable def scanned (file : OriginalFile) (h : PackageHeader) (state : InitializationFrame) : ApplicationScan :=
  PackageReaders.body file file.prefixBytes (bodyContext h state) (input h state)
    (if h.item.kind = .function then .returnOnly else .endOnly)
    (decide (h.item.kind = .procedure) && !state.initialized) h.catalog {}

theorem current_scan {file : OriginalFile} {length reader cells base state} {h : PackageHeader}
    (outside : h.inAction = false) :
    Completion.bodyScan (PackageReaders.completionCalls file length reader cells base) file.prefixBytes h state =
      scanned file h state := by
  unfold Completion.bodyScan
  rw [current_context outside, current_input outside]
  rfl

/-- The full native worker family is instantiated at this actual ordinary
routine frame, including its complete package and protected catalogues. -/
theorem full_entry {file h state} (frame : Frame file h state)
    (physical : PhysicalLibrary) (valid : file.Valid) (size : ValidText file.prefixBytes)
    (header : ReaderFrame file.prefixBytes h.frame)
    (complete : h.signature.info.completed ≤ h.signature.info.routines.length)
    (writes : CompletedFunctionWrites h.signature.info)
    (tables : Visibility.Catalog → Bodies)
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (bodyContext h state).arrayTypes)
      (tables h.catalog)) :
    Application.PhysicalEntry physical.toPhysicalWorkers (machine file (bodyContext h state) h.catalog tables)
      (scope file h state) (input h state) := by
  let root := ClosedPhysical.nativeContext (bodyContext h state)
  let p := machine file (bodyContext h state) h.catalog tables
  have rootEq : p.root = root := rfl
  have ctxEq : p.native (scope file h state) = root := rootEq
  have sizes : ∀ name ∈ root.names, name.staticLength ≤ maxSourceLength := by
    change ∀ name ∈ state.frame.names, name.staticLength ≤ maxSourceLength
    rw [frame.closed.names]
    exact fun _ member => False.elim (List.not_mem_nil member)
  have native := frame.statementFrame.native state.initialized (decide (h.item.kind = .procedure))
  have workers := MainPhysical.WorkerScanner.packedBodyWorkerFamily physical (file := file) root h.catalog valid size rfl sizes
    (FunctionBindings.valid_empty _) header.native.base.2.2.2.2.2.2.2.1 complete frame.typed
    (RoutineCatalogNative.header_formals_typed h frame.typed) writes same
  exact ⟨frame.family tables, frame.entry valid tables, frame.prior, rootEq ▸ workers,
    ctxEq ▸ native.1, ctxEq ▸ native.2⟩

/-- The ordinary suffix uses the complete source tree: getters, acquiring
calls and all admitted control compositions remain in its selected block. -/
structure FullBlockAt (w : PhysicalWorkers) (file : OriginalFile) (h : PackageHeader) (state : InitializationFrame)
    (static : Bodies) (env : Statements.Environment) (after : ApplicationScan) (code : Block) : Prop where
  source : Full.Composition file (bodyContext h state) h.catalog static
    (layout file.prefixBytes.length h.signature.info (bodyContext h state))
    (initializerLengths file.prefixBytes (bodyContext h state)) (input h state) code after
  anchored : Application.FullCheckedSourceTrace w (bodyMachine file h state static)
    (scope file h state) (input h state) after code
  masks : Application.FullMaskTrace file (bodyContext h state) h.catalog static (initializerLengths file.prefixBytes)
    (Application.masks (input h state)) code (Application.masks after)
  sites : Locking.Sites file (bodyMachine file h state static).sources h.catalog
    (input h state).acquiresProtected code after.acquiresProtected
  shape : code.PackageShape
  silent : h.item.kind = .function → code.Silent
  binders : code.LocalBinders (layout file.prefixBytes.length h.signature.info (bodyContext h state))
  noProcedures : h.item.kind = .function → code.NoProcedures
  calls : code.CallsMatch env
  covered : Included (code.footprint (layout file.prefixBytes.length h.signature.info (bodyContext h state)) env.functions)
    (scanEffects h.signature.info after)
  incoming : Included (scanEffects h.signature.info (input h state)) (scanEffects h.signature.info after)
  readers : Statements.ReaderFacts file (bodyContext h state) h.catalog static
    (initializerLengths file.prefixBytes (bodyContext h state))
  arrays : (bodyContext h state).ArraysReady file.prefixBytes
  started : file.first ≤ after.scan.position
  bounded : after.scan.position ≤ file.prefixBytes.length + 1
  compatible : ScalarMetadata.OverlayCompatible (bodyContext h state).scalarNames
    (bodyContext h state).declarationCount after.scan.facts
  path : after.scan.facts.path.Bounded

theorem FullBlockAt.unique {w file h state static env after one two}
    (first : FullBlockAt w file h state static env after one)
    (second : FullBlockAt w file h state static env after two) : one = two :=
  Application.FullSourceTrace.unique first.anchored.source second.anchored.source

theorem block_at {file : OriginalFile} {globals info state} {env : Statements.Environment}
    (physical : PhysicalLibrary) (valid : file.Valid) (size : ValidText file.prefixBytes)
    (before : PrefixFacts info env.functions env.library) (noLocals : env.functions.locals = [])
    (room : info.completed < info.routines.length)
    (header : ReaderFrame file.prefixBytes (packageHeader file.prefixBytes globals info).frame)
    (frame : Frame file (packageHeader file.prefixBytes globals info) state)
    (writes : CompletedFunctionWrites (packageHeader file.prefixBytes globals info).signature.info)
    (positive : (scanned file (packageHeader file.prefixBytes globals info) state).scan.position ≠ 0) :
    let h := packageHeader file.prefixBytes globals info
    (∃ code, FullBlockAt physical.toPhysicalWorkers file h state
      (env.functions.bodies (initialState info.stateSchema)) env (scanned file h state) code) ∧
      atBodyStop file.prefixBytes (scanned file h state).scan.position
        (if h.item.kind = .function then .returnOnly else .endOnly) = true ∧
      ((decide (h.item.kind = .procedure) && !state.initialized) = true →
        state.frame.position < (scanned file h state).scan.position) := by
  let h := packageHeader file.prefixBytes globals info
  let ctx := bodyContext h state
  let sc := scope file h state
  let first := input h state
  let raw := machine file ctx h.catalog (fun cat => CatalogDeclarations.lookup cat ctx.arrayTypes)
  let static := env.functions.bodies (initialState info.stateSchema)
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies h.catalog static
  let p := machine file ctx h.catalog tables
  let stop := if h.item.kind = .function then BodyStop.returnOnly else .endOnly
  let required := decide (h.item.kind = .procedure) && !state.initialized
  let out := Application.fullBody p sc first stop required
  obtain ⟨same, stored, procs⟩ := header_tables (file := file) (globals := globals) before noLocals room state
  have equality : scanned file h state = out := by
    unfold scanned PackageReaders.body
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    exact Application.fullBody_at_catalog raw sc same first stop required
  have accepted : out.scan.position ≠ 0 := equality ▸ positive
  have lookup : tables h.catalog = static := ControlNative.Ordinary.atCatalog_selected ..
  have declarations : SameDeclarations (CatalogDeclarations.lookup h.catalog ctx.arrayTypes) (tables h.catalog) := by
    rw [lookup]
    exact same
  have complete : h.signature.info.completed ≤ h.signature.info.routines.length := by
    have retained := (readSignature_exec file.prefixBytes globals info true).retains_fields
    have count := congrArg Metadata.completed retained
    change h.signature.info.completed = info.completed at count
    rw [count]
    change info.completed ≤ (readSignature file.prefixBytes globals info true).info.routines.length
    rw [(readSignature_tables file.prefixBytes globals info).lengths.2]
    exact Nat.le_of_lt room
  have entry := full_entry frame physical valid size header complete writes tables declarations
  obtain ⟨code, anchored, source⟩ := Application.full_body_source_workers physical p valid
    (fun _ => rfl) complete declarations entry accepted
  have result := Application.fullScan_result physical p ⟨.tail stop required, sc, first⟩
    (fun _ => rfl) p.layout entry accepted
  have role : sc.catalog.role = .packageRoutine ∨ sc.catalog.role = .protectedAction := by
    cases held : h.inAction <;> simp [sc, scope, PackageHeader.catalog, held]
  have covered := source.masks.coverage (Application.footprint_frame entry.entry role frame.closed_body_context stored)
  have composed := source.source
  change Full.Composition file ctx h.catalog (tables h.catalog)
    (layout file.prefixBytes.length h.signature.info ctx) (initializerLengths file.prefixBytes ctx)
    first code out at composed
  have readers : Statements.ReaderFacts file ctx h.catalog (tables h.catalog)
      (initializerLengths file.prefixBytes ctx) := entry.entry.readers
  have masks := source.masks
  change Application.FullMaskTrace file ctx h.catalog (tables h.catalog) (initializerLengths file.prefixBytes)
    (Application.masks first) code (Application.masks out) at masks
  rw [lookup] at composed readers masks
  have final := result.1.ready.entry
  dsimp only
  rw [equality]
  refine ⟨⟨code, composed, anchored, masks, source.sites, source.masks.package_shape frame.closed_body_context
    (fun c => PackageReaderShapes.lengths file.prefixBytes c), ?_, source.traits.2.1, ?_,
    procs.block source.traits.2.2.2, covered.block, covered.prior, readers, entry.entry.arrays,
    final.started, final.bounded, final.compatible, final.path⟩, result.2.1, result.2.2⟩
  · intro kind
    exact source.source.silent frame.closed_body_context.pure frame.closed_body_context.noArguments
      (by change decide (h.item.kind = .procedure) = false; rw [show h.item.kind = .function from kind]; rfl) source.traits.1
  · intro kind
    apply source.traits.2.2.1
    left
    change decide (h.item.kind = .procedure) = false
    rw [kind]
    rfl

end Silver.Packages.ProtectedObjects.OrdinarySource
