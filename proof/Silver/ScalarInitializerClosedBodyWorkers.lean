module

public import Silver.ScalarInitializerSingleWorkerBody
public import Silver.ScalarInitializerClosedStatements
public import Silver.ScalarClosedRoutineNativeFrame

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed MainPhysical ConditionNative ConditionNative.Reached ApplicationPackages

abbrev WorkerTrace (w : PhysicalWorkers) (file : OriginalFile) (ctx : ParseContext) (cat : Visibility.Catalog)
    (procedures : ProcedureBindings.Metadata) (static : Bodies) (before : ApplicationScan)
    (stop : BodyStop) (required : Bool) (code : ControlBlocks.Block) : Prop :=
  let tables := ControlNative.Ordinary.atCatalog (fun c => CatalogDeclarations.lookup c ctx.arrayTypes) cat static
  ControlNative.Ordinary.WorkerTrace w (machine file ctx tables)
    ⟨.bodyCall stop required, ⟨file.prefixBytes, ctx, cat, procedures⟩, before⟩ code

/-- The closed wrapper copies the selected statement scan, including the
return cursor and facts. Each nested body keeps the same original file. -/
theorem workerBody {file : OriginalFile} {state : ParserState} {count}
    (frame : StatementFrame file state count) (physical : PhysicalLibrary)
    (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    {cat : Visibility.Catalog} (role : cat.role = .closedLocal) (library : cat.library = {})
    (locals : FunctionBindings.ValidMetadata file.prefixBytes cat.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes cat.subtypes)
    (formals : Visibility.FormalNamesTyped cat.formals)
    {procedures : ProcedureBindings.Metadata} (earlier : ProcedureBindings.ValidMetadata file.prefixBytes procedures)
    {static : Bodies} (same : SameDeclarations (CatalogDeclarations.lookup cat state.arrayNames.types) static)
    (assigned : Bool) {stop required code after}
    (observed : body file required file.prefixBytes (procedurePrefixContext state count) (bodyOf ⟨state, assigned, false⟩)
      stop cat procedures = after)
    (present : after.position ≠ 0)
    (anchored : SourceTrace file (procedurePrefixContext state count) cat procedures static
      (applicationOf (bodyOf ⟨state, assigned, false⟩)) stop required code) :
    let c := procedurePrefixContext state count
    WorkerTrace physical.toPhysicalWorkers file c cat procedures static (applicationOf (bodyOf ⟨state, assigned, false⟩)) stop required code ∧
      BodyWorkerFrame physical.toPhysicalWorkers file (nativeContext c) cat static after.facts := by
  let c := procedurePrefixContext state count
  let before := applicationOf (bodyOf ⟨state, assigned, false⟩)
  let scope : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, c, cat, procedures⟩
  let raw := machine file c (fun visible => CatalogDeclarations.lookup visible c.arrayTypes)
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies cat static
  let p := machine file c tables
  have matched : tables cat = static := ControlNative.Ordinary.atCatalog_selected ..
  have same' : SameDeclarations (CatalogDeclarations.lookup cat c.arrayTypes) (tables cat) := matched ▸ same
  have sizes : ∀ name ∈ (nativeContext c).names, name.staticLength ≤ maxSourceLength := by
    change ∀ name ∈ state.names, _
    rw [frame.names]
    intro _ absent
    cases absent
  have seen : (p.ordinary_scan scope before stop required).scan = after := by
    unfold body at observed
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl] at observed
    exact (congrArg ApplicationScan.scan (raw.scan_at_catalog scope same before stop required)).symm.trans observed
  have native := frame.native assigned
  have family := Single.emptyBodyWorkerFamily physical (file := file) (nativeContext c) cat library original legal rfl
    sizes locals subtypes formals same'
  have entry : ControlNative.Ordinary.PhysicalEntry physical.toPhysicalWorkers p scope before :=
    ⟨frame.local tables role procedures, frame.entry original tables role library earlier assigned, family, native.1, native.2⟩
  obtain ⟨flow, trace⟩ := ControlNative.Ordinary.body_workers p physical (fun _ => rfl) entry (seen ▸ present) anchored
  have last : Predicate.Native.ValidFlow (nativeContext c) after.facts := seen ▸ flow
  exact ⟨trace, matched ▸ family c.scalarNames after.facts native.1 last⟩


/-- The procedure callback retains the complete scan while carrying physical
worker validity through the selected effect mode and every nested body. -/
theorem workerBodyScan {file : OriginalFile} {state : ParserState} {count}
    (frame : StatementFrame file state count) (physical : PhysicalLibrary)
    (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    {cat : Visibility.Catalog} (role : cat.role = .closedLocal) (library : cat.library = {})
    (locals : FunctionBindings.ValidMetadata file.prefixBytes cat.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes cat.subtypes)
    (formals : Visibility.FormalNamesTyped cat.formals)
    {procedures : ProcedureBindings.Metadata} (earlier : ProcedureBindings.ValidMetadata file.prefixBytes procedures)
    {static : Bodies} (same : SameDeclarations (CatalogDeclarations.lookup cat state.arrayNames.types) static)
    (assigned procedureEffects : Bool) {stop required code after}
    (observed : procedureBodyScan file required file.prefixBytes
      {procedurePrefixContext state count with procedureEffects := procedureEffects}
      (bodyFor ⟨state, assigned, false⟩ procedureEffects) stop cat procedures = after)
    (present : after.scan.position ≠ 0)
    (anchored : SourceTrace file ({procedurePrefixContext state count with procedureEffects := procedureEffects}) cat procedures static
      (applicationOf (bodyFor ⟨state, assigned, false⟩ procedureEffects)) stop required code) :
    let c := {procedurePrefixContext state count with procedureEffects := procedureEffects}
    WorkerTrace physical.toPhysicalWorkers file c cat procedures static (applicationOf (bodyFor ⟨state, assigned, false⟩ procedureEffects)) stop required code ∧
      BodyWorkerFrame physical.toPhysicalWorkers file (nativeContext c) cat static after.scan.facts := by
  let c := {procedurePrefixContext state count with procedureEffects := procedureEffects}
  let before := applicationOf (bodyFor ⟨state, assigned, false⟩ procedureEffects)
  let scope : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, c, cat, procedures⟩
  let raw := machine file c (fun visible => CatalogDeclarations.lookup visible c.arrayTypes)
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies cat static
  let p := machine file c tables
  have matched : tables cat = static := ControlNative.Ordinary.atCatalog_selected ..
  have same' : SameDeclarations (CatalogDeclarations.lookup cat c.arrayTypes) (tables cat) := matched ▸ same
  have sizes : ∀ name ∈ (nativeContext c).names, name.staticLength ≤ maxSourceLength := by
    change ∀ name ∈ state.names, _
    rw [frame.names]
    intro _ absent
    cases absent
  have seen : p.ordinary_scan scope before stop required = after := by
    unfold procedureBodyScan at observed
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl] at observed
    exact (raw.scan_at_catalog scope same before stop required).symm.trans observed
  have native := frame.native assigned procedureEffects
  have family := Single.emptyBodyWorkerFamily physical (file := file) (nativeContext c) cat library original legal rfl
    sizes locals subtypes formals same'
  have entry : ControlNative.Ordinary.PhysicalEntry physical.toPhysicalWorkers p scope before :=
    ⟨frame.local tables role procedures procedureEffects, frame.entry original tables role library earlier assigned procedureEffects, family, native.1, native.2⟩
  obtain ⟨flow, trace⟩ := ControlNative.Ordinary.body_workers p physical (fun _ => rfl) entry (seen ▸ present) anchored
  have last : Predicate.Native.ValidFlow (nativeContext c) after.scan.facts := seen ▸ flow
  exact ⟨trace, matched ▸ family c.scalarNames after.scan.facts native.1 last⟩

end Silver.ScalarFunctions.Initializers.ClosedPhysical
