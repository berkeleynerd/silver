module

public import Silver.ScalarWorkerOrdinaryScanner
public import Silver.ScalarInitializerClosedBodyWorkers

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Predicate Compose Occurrence Occurrence.Mixed ConditionNative.Reached ApplicationPackages

/-- Actual body argument of closed function and procedure declaration readers.
The routine prefix supplies its native context and the caller chooses whether
the body must contain a statement. -/
noncomputable def closedBody (w : PhysicalWorkers) (invocation : OriginalFile) (required : Bool)
    (text : Source) (ctx : ParseContext) (scan : BodyScan) (stop : BodyStop)
    (catalog : Visibility.Catalog) (procedures : ProcedureBindings.Metadata) : ApplicationScan :=
  let file := CatalogOperands.fileAt invocation text
  let p := ClosedPhysical.machine file ctx (fun c => CatalogDeclarations.lookup c ctx.arrayTypes)
  OrdinaryScan.read w p ⟨.bodyCall stop required, ⟨text, ctx, catalog, procedures⟩, applicationOf scan⟩

/-- Replacement in both declaration callers preserves the complete result,
including a zero cursor, independently of the eventual declaration decision. -/
theorem closed_body_scan {file : OriginalFile} {state : ParserState} {count}
    (frame : ClosedPhysical.StatementFrame file state count) (physical : PhysicalLibrary)
    (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    {cat : Visibility.Catalog} (role : cat.role = .closedLocal) (library : cat.library = {})
    (locals : FunctionBindings.ValidMetadata file.prefixBytes cat.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes cat.subtypes)
    (formals : Visibility.FormalNamesTyped cat.formals)
    {procedures : ProcedureBindings.Metadata} (earlier : ProcedureBindings.ValidMetadata file.prefixBytes procedures)
    (assigned required : Bool) (stop : BodyStop) (procedureEffects : Bool) :
    let c := {procedurePrefixContext state count with procedureEffects := procedureEffects}
    let first := bodyFor ⟨state, assigned, false⟩ procedureEffects
    closedBody physical.toPhysicalWorkers file required file.prefixBytes c first stop cat procedures =
      ClosedPhysical.procedureBodyScan file required file.prefixBytes c first stop cat procedures := by
  let c := {procedurePrefixContext state count with procedureEffects := procedureEffects}
  let tables := fun visible => CatalogDeclarations.lookup visible c.arrayTypes
  let p := ClosedPhysical.machine file c tables
  let before := applicationOf (bodyFor ⟨state, assigned, false⟩ procedureEffects)
  let scope : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, c, cat, procedures⟩
  have sizes : ∀ name ∈ (ClosedPhysical.nativeContext c).names, name.staticLength ≤ maxSourceLength := by
    change ∀ name ∈ state.names, _
    rw [frame.names]
    intro _ absent
    cases absent
  have native := frame.native assigned procedureEffects
  have family := Single.emptyBodyWorkerFamily physical (file := file) (ClosedPhysical.nativeContext c) cat
    library original legal rfl sizes locals subtypes formals (bodies := tables cat) (fun _ => rfl)
  have entry : ControlNative.Ordinary.PhysicalEntry physical.toPhysicalWorkers p scope before :=
    ⟨frame.local tables role procedures procedureEffects, frame.entry original tables role library earlier assigned procedureEffects, family, native.1, native.2⟩
  have pick : (ControlNative.Ordinary.Routine.bodyCall stop required).Selected scope before := by cases required <;> trivial
  dsimp only
  unfold closedBody ClosedPhysical.procedureBodyScan
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  exact OrdinaryScan.read_equal physical p (fun _ => rfl) _ entry pick

/-- Pure functions consume only the body projection of the same complete
physical scan. Procedure callbacks use `closed_body_scan` and retain its metadata. -/
theorem closed_body {file : OriginalFile} {state : ParserState} {count}
    (frame : ClosedPhysical.StatementFrame file state count) (physical : PhysicalLibrary)
    (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    {cat : Visibility.Catalog} (role : cat.role = .closedLocal) (library : cat.library = {})
    (locals : FunctionBindings.ValidMetadata file.prefixBytes cat.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes cat.subtypes)
    (formals : Visibility.FormalNamesTyped cat.formals)
    {procedures : ProcedureBindings.Metadata} (earlier : ProcedureBindings.ValidMetadata file.prefixBytes procedures)
    (assigned required : Bool) (stop : BodyStop) :
    let c := procedurePrefixContext state count
    let first := bodyOf ⟨state, assigned, false⟩
    (closedBody physical.toPhysicalWorkers file required file.prefixBytes c first stop cat procedures).scan =
      ClosedPhysical.body file required file.prefixBytes c first stop cat procedures := by
  exact congrArg ApplicationScan.scan
    (closed_body_scan frame physical original legal role library locals subtypes formals earlier assigned required stop false)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
