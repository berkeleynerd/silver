module

public import Silver.ScalarControlPackageEntry
public import Silver.ScalarControlPackageBlockShape
public import Silver.ScalarControlApplicationSourceBody

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Predicate Compose Packages PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageSourceEffects EffectSummaries
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers ControlBlocks


/-- Completing a header rewrites its body names and formal spans. The two
readers of earlier calls still select the same ordinal, signature and summary. -/
theorem header_tables {file : OriginalFile} {globals : ParserState} {info : Metadata} {env : Statements.Environment}
    (before : PrefixFacts info env.functions env.library) (locals : env.functions.locals = [])
    (room : info.completed < info.routines.length) (s : InitializationFrame) :
    let h := packageHeader file.prefixBytes globals info
    let static := env.functions.bodies (initialState info.stateSchema)
    SameDeclarations (CatalogDeclarations.lookup h.catalog (bodyContext h s).arrayTypes) static ∧
      env.functions.StoredReads h.signature.info ∧ (scope file h s).tables.Matches env := by
  let h := packageHeader file.prefixBytes globals info
  have tables : CompletedTables info h.signature.info := readSignature_tables file.prefixBytes globals info
  have states := readSignature_states file.prefixBytes globals info true
  have count := congrArg Metadata.completed (readSignature_exec file.prefixBytes globals info true).retains_fields
  change h.signature.info.completed = info.completed at count
  have available : h.signature.info.completed ≤ h.signature.info.routines.length := by
    rw [count, tables.lengths.2]
    exact Nat.le_of_lt room
  have members : env.library.effects = ApplicationPackageCalls.completedEnvironment h.signature.info :=
    before.members.trans (completing_environment file.prefixBytes globals info).symm
  refine ⟨CatalogDeclarations.sameDeclarations h.catalog (bodyContext h s).arrayTypes env.functions ?_ ?_
    (before.slots.transfer before.length tables) (before.length.trans count.symm) available _,
    before.reads.transfer before.length states tables, ?_⟩
  · rw [locals]
    rfl
  · rw [locals]
    rfl
  · constructor
    · intro bad
      change h.catalog.role = .main ∨ h.catalog.role = .closedLocal at bad
      cases held : h.inAction <;> simp [PackageHeader.catalog, held] at bad
    · intro _ i positive within kind
      have row := ApplicationPackageCalls.completedEnvironment_lookup h.signature.info i positive within available
      have effect : Packages.lookupRoutine env.library.effects i = some ⟨(h.signature.info.routineAt i).signature h.signature.info,
          (h.signature.info.routineAt i).effects h.signature.info⟩ := by rw [members]; exact row
      have signature := congrArg (Option.map RoutineEffects.signature) effect
      have earlier : i ≤ info.completed := by
        rw [← count]
        exact within
      have slot : ProcedureSlot h.signature.info env.library i :=
        before.procedureSlots.earlier tables states positive earlier rfl
      refine ⟨?_, effect, slot kind⟩
      change Packages.lookupRoutine env.library.environment.signatures i =
        some ((h.signature.info.routineAt i).signature h.signature.info)
      rw [before.localOn.footprints.1]
      simpa only [Packages.lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte, List.getElem?_map, Option.map_some] using signature

/-- The source decoder uses the declarations in scope at the ordinary routine's
body. All other catalogues retain their native lookup. -/
noncomputable def bodyMachine (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) (static : Bodies) :
    ControlNative.Ordinary.OriginalBody file :=
  let c := bodyContext h s
  let raw := machine file c h.catalog (fun cat => CatalogDeclarations.lookup cat c.arrayTypes)
  machine file c h.catalog (ControlNative.Ordinary.atCatalog raw.sources.bodies h.catalog static)

structure BlockAt (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame)
    (static : Bodies) (env : Statements.Environment) (after : ApplicationScan) (code : Block) : Prop where
  source : Composition file (bodyContext h s) h.catalog static (layout file.prefixBytes.length h.signature.info (bodyContext h s))
    (initializerLengths file.prefixBytes (bodyContext h s)) (input h s) code after
  anchored : Application.SourceTrace (bodyMachine file h s static) (scope file h s) (input h s) after code
  shape : code.PackageShape
  silent : h.item.kind = .function → code.Silent
  binders : code.LocalBinders (layout file.prefixBytes.length h.signature.info (bodyContext h s))
  noProcedures : h.item.kind = .function → code.NoProcedures
  calls : code.CallsMatch env
  covered : Included (code.footprint (layout file.prefixBytes.length h.signature.info (bodyContext h s)) env.functions)
    (scanEffects h.signature.info after)
  incoming : Included (scanEffects h.signature.info (input h s)) (scanEffects h.signature.info after)
  readers : Statements.ReaderFacts file (bodyContext h s) h.catalog static (initializerLengths file.prefixBytes (bodyContext h s))
  arrays : (bodyContext h s).ArraysReady file.prefixBytes
  started : file.first ≤ after.scan.position
  bounded : after.scan.position ≤ file.prefixBytes.length + 1
  compatible : ScalarMetadata.OverlayCompatible (bodyContext h s).scalarNames (bodyContext h s).declarationCount after.scan.facts
  path : after.scan.facts.path.Bounded

/-- Both package routine kinds call the ranked reader on this header's real
post-output context, masks and stop. Positive returns produce the same block
used for the next semantic execution and its stored read/write summary. -/
theorem block_at {file : OriginalFile} {globals info s} {env : Statements.Environment} (valid : file.Valid)
    (before : PrefixFacts info env.functions env.library) (locals : env.functions.locals = [])
    (room : info.completed < info.routines.length) (frame : Frame file (packageHeader file.prefixBytes globals info) s)
    (stop : BodyStop) (required : Bool)
    (accepted : (tail file file.prefixBytes (bodyContext (packageHeader file.prefixBytes globals info) s) (input (packageHeader file.prefixBytes globals info) s) stop required
      (packageHeader file.prefixBytes globals info).catalog {}).scan.position ≠ 0) :
    let h := packageHeader file.prefixBytes globals info
    let after := tail file file.prefixBytes (bodyContext h s) (input h s) stop required h.catalog {}
    (∃ code, BlockAt file h s (env.functions.bodies (initialState info.stateSchema)) env after code) ∧
      atBodyStop file.prefixBytes after.scan.position stop = true ∧
      (required = true → s.frame.position < after.scan.position) := by
  let h := packageHeader file.prefixBytes globals info
  let c := bodyContext h s
  let sc := scope file h s
  let first := input h s
  let raw := machine file c h.catalog (fun cat => CatalogDeclarations.lookup cat c.arrayTypes)
  let static := env.functions.bodies (initialState info.stateSchema)
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies h.catalog static
  let p := machine file c h.catalog tables
  let out := Application.body p sc first stop required
  obtain ⟨same, stored, procs⟩ := header_tables (file := file) (globals := globals) before locals room s
  have physical : tail file file.prefixBytes c first stop required h.catalog {} = out := by
    unfold tail
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    exact Application.body_at_catalog raw sc same first stop required
  have success : out.scan.position ≠ 0 := physical ▸ accepted
  have lookup : tables h.catalog = static := ControlNative.Ordinary.atCatalog_selected ..
  have inputs := frame.entry valid tables
  obtain ⟨code, anchored, recovered⟩ := Application.body_source p (frame.family tables) inputs frame.prior success
  obtain ⟨source, traits, trace⟩ := recovered
  have privateRole : h.catalog.role = .packageRoutine ∨ h.catalog.role = .protectedAction := by
    cases held : h.inAction <;> simp [PackageHeader.catalog, held]
  have covered := trace.coverage (Application.footprint_frame inputs privateRole frame.closed_body_context stored)
  have calls := procs.block traits.2.2.2
  obtain ⟨scan, stopped, advanced⟩ := Application.body_reading p (frame.family tables) inputs frame.prior success
  have result := scan.entry
  change Composition file c h.catalog (tables h.catalog) (layout file.prefixBytes.length h.signature.info c)
    (initializerLengths file.prefixBytes c) first code out at source
  have readers : Statements.ReaderFacts file c h.catalog (tables h.catalog) (initializerLengths file.prefixBytes c) := inputs.readers
  rw [lookup] at source readers
  change (∃ code, BlockAt file h s static env _ code) ∧ _
  rw [physical]
  refine ⟨⟨code, source, anchored, trace.package_shape frame.closed_body_context (fun c => PackageReaderShapes.lengths file.prefixBytes c),
    (fun kind => source.silent frame.closed_body_context.pure frame.closed_body_context.noArguments
      (by change decide (h.item.kind = .procedure) = false; simp [kind]) traits.1),
    traits.2.1, ?_, calls, covered.block, covered.prior, readers, inputs.arrays, result.started, result.bounded,
    result.compatible, result.path⟩, stopped, advanced⟩
  intro kind
  apply traits.2.2.1
  left
  change decide (h.item.kind = .procedure) = false
  rw [kind]
  rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
