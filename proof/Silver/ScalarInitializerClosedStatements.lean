module

public import Silver.ScalarInitializerClosedParameterEntry
public import Silver.ScalarControlOrdinarySourceBody

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions ApplicationPackages

/-- Decode the positive native scan against the reached function signatures.
The semantic statement block keeps the actual procedure lookups and restrictions. -/
theorem statements {file : OriginalFile} {state : ParserState} {count : Nat} (source : StatementFrame file state count)
    (valid : file.Valid) (pure : state.pure = true) {catalog : Visibility.Catalog}
    (role : catalog.role = .closedLocal) (library : catalog.library = {})
    {procedures : ProcedureBindings.Metadata} (earlier : ProcedureBindings.ValidMetadata file.prefixBytes procedures)
    {semantic : Bodies} (same : SameDeclarations (CatalogDeclarations.lookup catalog state.arrayNames.types) semantic)
    (assigned : Bool) (stop : BodyStop) (required : Bool)
    (accepted : (body file required file.prefixBytes (procedurePrefixContext state count) (bodyOf ⟨state, assigned, false⟩)
      stop catalog procedures).position ≠ 0) :
    let ctx := procedurePrefixContext state count
    let scope : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, ctx, catalog, procedures⟩
    ∃ (after : ApplicationScan) (code : ControlBlocks.Block),
      body file required file.prefixBytes ctx (bodyOf ⟨state, assigned, false⟩) stop catalog procedures = after.scan ∧
      SourceTrace file ctx catalog procedures semantic (applicationOf (bodyOf ⟨state, assigned, false⟩)) stop required code ∧
      ControlBlocks.Composition file ctx catalog semantic localLayout (initializerLengths file.prefixBytes ctx)
        (applicationOf (bodyOf ⟨state, assigned, false⟩)) code after ∧
      code.Silent ∧ (procedures.items = [] → code.NoProcedures) ∧ scope.tables.selectedBlock code ∧
      Statements.ReaderFacts file ctx catalog semantic (initializerLengths file.prefixBytes ctx) ∧
      ctx.ArraysReady file.prefixBytes ∧ file.first ≤ after.scan.position ∧ after.scan.position ≤ file.prefixBytes.length + 1 ∧
      ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount after.scan.facts ∧ after.scan.facts.path.Bounded := by
  let c := procedurePrefixContext state count
  let start := applicationOf (bodyOf ⟨state, assigned, false⟩)
  let scope : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, c, catalog, procedures⟩
  let raw := machine file c (fun cat => CatalogDeclarations.lookup cat c.arrayTypes)
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies catalog semantic
  let p := machine file c tables
  let after := p.ordinary_scan scope start stop required
  have physical : body file required file.prefixBytes c start.scan stop catalog procedures = after.scan := by
    unfold body
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    exact congrArg ApplicationScan.scan (raw.scan_at_catalog scope same start stop required)
  have success : after.scan.position ≠ 0 := physical ▸ accepted
  have table : tables catalog = semantic := ControlNative.Ordinary.atCatalog_selected ..
  have entry := source.entry valid tables role library earlier assigned
  have place := source.local tables role procedures
  have returned := (p.ordinary_scan_reading place entry rfl success).2.1
  obtain ⟨code, anchored, original, loops, _, noProcedures, selected⟩ :=
    ControlNative.Ordinary.body_source p place entry success
  change ControlBlocks.Composition file c catalog (tables catalog) localLayout (initializerLengths file.prefixBytes c) start code after at original
  have readers : Statements.ReaderFacts file c catalog (tables catalog) (initializerLengths file.prefixBytes c) := entry.readers
  rw [table] at original readers
  have closed : c.hasArguments = false := by change decide (state.dynamicFirst ≠ 0) = false; simp [source.noArgument]
  exact ⟨after, code, physical, anchored, original, original.silent pure closed rfl loops, fun empty => noProcedures (.inr ⟨role, empty⟩), selected,
    readers, entry.arrays, returned.started, returned.bounded, returned.compatible, returned.path⟩


/-- A procedure retains the whole native scan and its source-derived effects.
Only selection data is returned here; output silence is not assumed. -/
theorem procedure_statements {file : OriginalFile} {state : ParserState} {count : Nat} (source : StatementFrame file state count)
    (valid : file.Valid) {catalog : Visibility.Catalog}
    (role : catalog.role = .closedLocal) (library : catalog.library = {})
    {procedures : ProcedureBindings.Metadata} (earlier : ProcedureBindings.ValidMetadata file.prefixBytes procedures)
    {semantic : Bodies} (same : SameDeclarations (CatalogDeclarations.lookup catalog state.arrayNames.types) semantic)
    (assigned : Bool) (stop : BodyStop) (required : Bool)
    (accepted : (procedureBodyScan file required file.prefixBytes (ProcedureBodyNative.procedureContext state count) (bodyFor ⟨state, assigned, false⟩ true)
      stop catalog procedures).scan.position ≠ 0) :
    let ctx := ProcedureBodyNative.procedureContext state count
    let scope : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, ctx, catalog, procedures⟩
    ∃ (after : ApplicationScan) (code : ControlBlocks.Block),
      procedureBodyScan file required file.prefixBytes ctx (bodyFor ⟨state, assigned, false⟩ true) stop catalog procedures = after ∧
      SourceTrace file ctx catalog procedures semantic (applicationOf (bodyFor ⟨state, assigned, false⟩ true)) stop required code ∧
      ControlBlocks.Composition file ctx catalog semantic localLayout (initializerLengths file.prefixBytes ctx)
        (applicationOf (bodyFor ⟨state, assigned, false⟩ true)) code after ∧
      (procedures.items = [] → code.NoProcedures) ∧ scope.tables.selectedBlock code ∧
      Statements.ReaderFacts file ctx catalog semantic (initializerLengths file.prefixBytes ctx) ∧
      ctx.ArraysReady file.prefixBytes ∧ file.first ≤ after.scan.position ∧ after.scan.position ≤ file.prefixBytes.length + 1 ∧
      ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount after.scan.facts ∧ after.scan.facts.path.Bounded := by
  let c := ProcedureBodyNative.procedureContext state count
  let start := applicationOf (bodyFor ⟨state, assigned, false⟩ true)
  let scope : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, c, catalog, procedures⟩
  let raw := machine file c (fun cat => CatalogDeclarations.lookup cat c.arrayTypes)
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies catalog semantic
  let p := machine file c tables
  let after := p.ordinary_scan scope start stop required
  have physical : procedureBodyScan file required file.prefixBytes c start.scan stop catalog procedures = after := by
    unfold procedureBodyScan
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    exact raw.scan_at_catalog scope same start stop required
  have success : after.scan.position ≠ 0 := physical ▸ accepted
  have table : tables catalog = semantic := ControlNative.Ordinary.atCatalog_selected ..
  have entry := source.entry valid tables role library earlier assigned true
  have place := source.local tables role procedures true
  have returned := (p.ordinary_scan_reading place entry rfl success).2.1
  obtain ⟨code, anchored, original, _, _, noProcedures, selected⟩ :=
    ControlNative.Ordinary.body_source p place entry success
  change ControlBlocks.Composition file c catalog (tables catalog) localLayout (initializerLengths file.prefixBytes c) start code after at original
  have readers : Statements.ReaderFacts file c catalog (tables catalog) (initializerLengths file.prefixBytes c) := entry.readers
  rw [table] at original readers
  exact ⟨after, code, physical, anchored, original, fun empty => noProcedures (.inr ⟨role, empty⟩), selected,
    readers, entry.arrays, returned.started, returned.bounded, returned.compatible, returned.path⟩

end Silver.ScalarFunctions.Initializers.ClosedPhysical
