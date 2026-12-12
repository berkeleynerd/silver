module

public import Silver.ProtectedActionCurrentScan
public import Silver.ScalarControlPackageBlock

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ApplicationPackageFrameLayout Initializers EffectSummaries
open ApplicationPackageSourceEffects

/-- Rebinding changes only the bodies behind the reached declaration table.
The context, input scan, file and protected catalogue are the current
completion's actual operands. -/
noncomputable def blockMachine (file : OriginalFile) (calls : Completion.Calls)
    (h : PackageHeader) (state : InitializationFrame) (static : Bodies) :
    Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.OriginalBody file :=
  let ctx := Completion.context calls h state
  let raw := PackageBody.machine file ctx h.catalog
    (fun catalog => CatalogDeclarations.lookup catalog ctx.arrayTypes)
  PackageBody.machine file ctx h.catalog
    (Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.atCatalog
      raw.sources.bodies h.catalog static)

/-- One source-selected action block carries its actual disabled completion
operands, the same executable composition, all reader facts and both native
effect-mask bounds. No executable-prefix validity is assumed here. -/
structure ActionBlockAt (file : OriginalFile) (calls : Completion.Calls)
    (h : PackageHeader) (state : InitializationFrame) (static : Bodies)
    (env : Statements.Environment) (after : ApplicationScan) (code : Block) : Prop where
  locked : h.inAction = true
  anchored : Application.SourceTrace (blockMachine file calls h state static)
    ⟨file.prefixBytes, Completion.context calls h state, h.catalog, {}⟩
    (Completion.input calls h state) after code
  source : Composition file (Completion.context calls h state) h.catalog static
    (layout file.prefixBytes.length h.signature.info (Completion.context calls h state))
    (initializerLengths file.prefixBytes (Completion.context calls h state))
    (Completion.input calls h state) code after
  shape : code.PackageShape
  silent : code.Silent
  noProcedures : code.NoProcedures
  loopFree : ActionControl.LoopFree code
  allowed : actionBlock code = true
  binders : code.LocalBinders
    (layout file.prefixBytes.length h.signature.info (Completion.context calls h state))
  callsMatch : code.CallsMatch env
  covered : Included
    (code.footprint (layout file.prefixBytes.length h.signature.info (Completion.context calls h state)) env.functions)
    (scanEffects h.signature.info after)
  incoming : Included (scanEffects h.signature.info (Completion.input calls h state))
    (scanEffects h.signature.info after)
  readers : Statements.ReaderFacts file (Completion.context calls h state) h.catalog static
    (initializerLengths file.prefixBytes (Completion.context calls h state))
  arrays : (Completion.context calls h state).ArraysReady file.prefixBytes
  started : file.first ≤ after.scan.position
  bounded : after.scan.position ≤ file.prefixBytes.length + 1
  compatible : ScalarMetadata.OverlayCompatible (Completion.context calls h state).scalarNames
    (Completion.context calls h state).declarationCount after.scan.facts
  path : after.scan.facts.path.Bounded

theorem ActionBlockAt.unique {file calls h state static env after a b}
    (one : ActionBlockAt file calls h state static env after a)
    (two : ActionBlockAt file calls h state static env after b) : a = b :=
  Application.SourceTrace.unique one.anchored two.anchored

/-- The complete body obligations belong to this same decoded block. This
requires no runtime invocation, callable-prefix semantics or validity guard
on a future caller world. -/
theorem ActionBlockAt.checked {file calls h state static env after code}
    (block : ActionBlockAt file calls h state static env after code) :
    let ctx := Completion.context calls h state
    let frame := layout file.prefixBytes.length h.signature.info ctx
    ∃ checks, code.check ctx frame static (ctx.flow (Completion.input calls h state).scan.facts) =
      some ⟨ctx.flow after.scan.facts, checks⟩ ∧ discharged checks = true :=
  block.source.checked block.readers

/-- A positive current action tail constructs its checked source block at
the actual completion context and input. Declaration and read-mask agreement
are structural; procedure-call matching follows from the action's disabled
call permission, without a semantic library or procedure-slot premise. -/
theorem package_block_at {file : OriginalFile} {length reader cells base h state static}
    {env : Statements.Environment}
    (frame : PackageBody.Frame file h state) (valid : file.Valid) (locked : h.inAction = true)
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (context state).arrayTypes) static)
    (stored : env.functions.StoredReads h.signature.info)
    (positive : (Completion.bodyScan (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes h state).scan.position ≠ 0) :
    let calls := PackageReaders.completionCalls file length reader cells base
    let actual := Completion.bodyScan calls file.prefixBytes h state
    (∃ code, ActionBlockAt file calls h state static env actual code) ∧
      atBodyStop file.prefixBytes actual.scan.position
        (if h.item.kind = .function then .returnOnly else .endOnly) = true ∧
      ((decide (h.item.kind = .procedure) && !state.initialized) = true →
        state.frame.position < actual.scan.position) := by
  let calls := PackageReaders.completionCalls file length reader cells base
  let ctx := context state
  let entered := scope file h state
  let before := input state
  let stop := if h.item.kind = .function then BodyStop.returnOnly else BodyStop.endOnly
  let required := decide (h.item.kind = .procedure) && !state.initialized
  let raw := PackageBody.machine file ctx h.catalog
    (fun catalog => CatalogDeclarations.lookup catalog ctx.arrayTypes)
  let tables := Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.atCatalog
    raw.sources.bodies h.catalog static
  let machine := PackageBody.machine file ctx h.catalog tables
  let out := Application.body machine entered before stop required
  have currentContext : Completion.context calls h state = ctx :=
    current_context calls h state locked rfl
  have currentInput : Completion.input calls h state = before :=
    current_input calls h state locked rfl
  have rawScan : Completion.bodyScan calls file.prefixBytes h state =
      Application.body raw entered before stop required := by
    rw [PackageReaders.action_bodyScan_eq file length reader cells base file.prefixBytes h state locked]
    unfold Completion.bodyScan
    rw [current_context (Completion.originalCalls file length reader cells base) h state locked rfl,
      current_input (Completion.originalCalls file length reader cells base) h state locked rfl]
    change PackageBody.tail file file.prefixBytes ctx before stop required h.catalog {} = _
    unfold PackageBody.tail
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    rfl
  have physical : Completion.bodyScan calls file.prefixBytes h state = out :=
    rawScan.trans (Application.body_at_catalog raw entered same before stop required)
  have success : out.scan.position ≠ 0 := physical ▸ positive
  have lookup : tables h.catalog = static :=
    Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.atCatalog_selected ..
  have inputs := entry frame valid locked tables
  obtain ⟨code, anchored, source, traits, trace⟩ :=
    Application.body_source machine (family frame tables) inputs (prior frame) success
  have noProcedures : code.NoProcedures := traits.2.2.1 (.inl rfl)
  have silent : code.Silent :=
    source.silent frame.closed_context.pure frame.closed_context.noArguments rfl traits.1
  have loopFree : ActionControl.LoopFree code :=
    ActionControl.source_loop_free (locked_role locked) anchored
  have allowed : actionBlock code = true := by
    apply ActionStatements.block trace frame.closed_context (locked_role locked) _ _ loopFree noProcedures silent
    · change ((context state).hasArguments || false) = false
      rw [frame.closed_context.noArguments]
      rfl
    · exact ActionExpressions.lengths frame.closed_context.noNames
  have role : entered.catalog.role = .packageRoutine ∨ entered.catalog.role = .protectedAction :=
    Or.inr (locked_role locked)
  have coverage := trace.coverage
    (Application.footprint_frame inputs role frame.closed_context stored)
  obtain ⟨scan, stopped, advanced⟩ :=
    Application.body_reading machine (family frame tables) inputs (prior frame) success
  have final := scan.entry
  change Composition file ctx h.catalog (tables h.catalog)
    (layout file.prefixBytes.length h.signature.info ctx) (initializerLengths file.prefixBytes ctx)
    before code out at source
  have readers : Statements.ReaderFacts file ctx h.catalog (tables h.catalog)
      (initializerLengths file.prefixBytes ctx) := inputs.readers
  rw [lookup] at source readers
  have checked : ActionBlockAt file calls h state static env out code := by
    refine ⟨locked, ?_, ?_, trace.package_shape frame.closed_context
      (fun c => PackageReaderShapes.lengths file.prefixBytes c), silent, noProcedures, loopFree,
      allowed, ?_, Block.noProcedures_match noProcedures env, ?_, ?_, ?_, ?_,
      final.started, final.bounded, ?_, final.path⟩
    · dsimp only [blockMachine]
      rw [currentContext, currentInput]
      exact anchored
    · rw [currentContext, currentInput]
      exact source
    · rw [currentContext]
      exact traits.2.1
    · rw [currentContext]
      exact coverage.block
    · rw [currentInput]
      exact coverage.prior
    · rw [currentContext]
      exact readers
    · rw [currentContext]
      exact inputs.arrays
    · rw [currentContext]
      exact final.compatible
  dsimp only
  refine ⟨⟨code, physical.symm ▸ checked⟩, ?_, ?_⟩
  · rw [physical]
    exact stopped
  · intro needed
    rw [physical]
    exact advanced needed

/-- An existing source selection receives the certificate for that exact
block, by deterministic decoding. The semantic and checked-body witnesses
therefore cannot silently select a different executable. -/
theorem package_block_selected {file : OriginalFile} {length reader cells base h state static}
    {env : Statements.Environment} {code : Block}
    (frame : PackageBody.Frame file h state) (valid : file.Valid) (locked : h.inAction = true)
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (context state).arrayTypes) static)
    (stored : env.functions.StoredReads h.signature.info)
    (positive : (Completion.bodyScan (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes h state).scan.position ≠ 0)
    (selected : let calls := PackageReaders.completionCalls file length reader cells base
      Application.SourceTrace (blockMachine file calls h state static)
        ⟨file.prefixBytes, Completion.context calls h state, h.catalog, {}⟩
        (Completion.input calls h state) (Completion.bodyScan calls file.prefixBytes h state) code) :
    let calls := PackageReaders.completionCalls file length reader cells base
    ActionBlockAt file calls h state static env
      (Completion.bodyScan calls file.prefixBytes h state) code := by
  obtain ⟨⟨decoded, checked⟩, _, _⟩ := package_block_at (env := env) frame valid locked same stored positive
  exact Application.SourceTrace.unique checked.anchored selected ▸ checked

end Silver.Packages.ProtectedObjects.ActionSource
