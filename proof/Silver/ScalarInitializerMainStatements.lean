module

public import Silver.ScalarInitializerMainStatementTables
public import Silver.ScalarControlOrdinarySourceBody
public import Silver.ScalarControlApplicationSourceBody

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ApplicationPackages ExpressionFunctions ControlBlocks
open ControlNative.Ordinary (OriginalBody)

/-- Read_Statements selects Read_Body; the packed Package_Main_At calls
Application_Tail directly on the same physical Main context. -/
inductive BodyKind | ordinary | application

/-- Compile invokes the ordinary dispatcher on a single source file.
Application_Analyze invokes the package-aware dispatcher on the packed Main. -/
def BodyKind.ofFile : OriginalFile → BodyKind
  | .single _ => .ordinary
  | .packed _ _ => .application

noncomputable def BodyKind.invoke (kind : BodyKind) {file} (p : OriginalBody file) (scope : ControlNative.Ordinary.Scope)
    (start : ApplicationScan) (stop : BodyStop) (required : Bool) : ApplicationScan :=
  match kind with
  | .ordinary => p.ordinary_scan scope start stop required
  | .application => ControlNative.Application.body p scope start stop required

noncomputable def statementTail (kind : BodyKind) (invocation : OriginalFile) (root : Predicate.Native.Context)
    (text : Source) (c : ParseContext) (input : ApplicationScan) (stop : BodyStop) (required : Bool)
    (catalog : Visibility.Catalog) (procedures : ProcedureBindings.Metadata) : ApplicationScan :=
  let file := CatalogOperands.fileAt invocation text
  let p := statementMachine file root (fun cat => CatalogDeclarations.lookup cat c.arrayTypes)
  kind.invoke p ⟨text, c, catalog, procedures⟩ input stop required

noncomputable def mainScan (file : OriginalFile) (kind : BodyKind) (start : ScanResult) (info : PackageBindings.Metadata) :=
  statementTail kind file (Adapter.contextOf start) file.prefixBytes (contextOf start) (applicationOf (bodyOf start))
    .endOnly true (mainCatalog start.state info) start.state.procedures

def BodyKind.Trace {file} (kind : BodyKind) (p : OriginalBody file) (scope : ControlNative.Ordinary.Scope)
    (before after : ApplicationScan) (code : Block) : Prop :=
  match kind with
  | .ordinary => ControlNative.Ordinary.SourceTrace p scope before .endOnly true code
  | .application => ControlNative.Application.SourceTrace p scope before after code

theorem BodyKind.Trace.unique {file kind p scope before after a b}
    (one : BodyKind.Trace (file := file) kind p scope before after a) (two : kind.Trace p scope before after b) : a = b := by
  cases kind with
  | ordinary => exact ControlNative.Ordinary.SourceTrace.unique one two
  | application => exact ControlNative.Application.SourceTrace.unique one two

structure BlockAt (file : OriginalFile) (start : ScanResult) (info : PackageBindings.Metadata)
    (env : Statements.Environment) (after : ApplicationScan) (code : Block) (kind : BodyKind := .ofFile file) : Prop where
  anchored : let scope := statementScope file start info
    let tables := ControlNative.Ordinary.atCatalog (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
      scope.catalog (env.functions.bodies (initialState info.stateSchema))
    kind.Trace (statementMachine file (Adapter.contextOf start) tables) scope (applicationOf (bodyOf start)) after code
  source : Composition file (contextOf start) (mainCatalog start.state info) (env.functions.bodies (initialState info.stateSchema))
    localLayout (initializerLengths file.prefixBytes (contextOf start)) (applicationOf (bodyOf start)) code after
  binders : code.LocalBinders localLayout
  calls : code.CallsMatch env
  readers : Statements.ReaderFacts file (contextOf start) (mainCatalog start.state info) (env.functions.bodies (initialState info.stateSchema))
    (initializerLengths file.prefixBytes (contextOf start))

theorem BlockAt.unique {file start info env after kind a b}
    (one : BlockAt file start info env after a kind) (two : BlockAt file start info env after b kind) : a = b :=
  BodyKind.Trace.unique one.anchored two.anchored

private theorem BodyKind.rebind (k : BodyKind) {file} (p : OriginalBody file) (scope : ControlNative.Ordinary.Scope) {semantic}
    (same : SameDeclarations (p.sources.bodies scope.catalog) semantic) (before stop required) :
    k.invoke p scope before stop required =
      k.invoke (p.rebind (ControlNative.Ordinary.atCatalog p.sources.bodies scope.catalog semantic)) scope before stop required := by
  cases k with
  | ordinary => exact p.scan_at_catalog scope same before stop required
  | application => exact ControlNative.Application.body_at_catalog p scope same before stop required

private theorem statement_reading {file start info} (frame : StatementFrame file start info) (valid : file.Valid)
    (tables : Visibility.Catalog → Bodies) (k : BodyKind)
    (accepted : (k.invoke (statementMachine file (Adapter.contextOf start) tables) (statementScope file start info)
      (applicationOf (bodyOf start)) .endOnly true).scan.position ≠ 0) :
    let p := statementMachine file (Adapter.contextOf start) tables
    let scope := statementScope file start info
    let initial := applicationOf (bodyOf start)
    let after := k.invoke p scope initial .endOnly true
    ∃ code, k.Trace p scope initial after code ∧ ControlNative.Ordinary.SourceBlock p scope initial.allowProcedureCalls initial after code := by
  let p := statementMachine file (Adapter.contextOf start) tables
  have entry := frame.entry valid tables
  cases k with
  | ordinary => exact ControlNative.Ordinary.body_source p (frame.local tables) entry accepted
  | application =>
    obtain ⟨code, anchored, original⟩ := ControlNative.Application.body_source p (frame.family tables) entry
      (statement_prior file start info) accepted
    exact ⟨code, anchored, original.source, original.traits⟩

/-- A positive result of either original Main body reader supplies its own
statement block. All recursive function and procedure calls use the reached
declaration tables, including library calls whose state changes in the body. -/
theorem AtBegin.blockAt {p args initial stores read final rows checks inherited}
    (source : AtBegin p args initial stores read final rows checks inherited) (valid : p.file.Valid)
    (typed : p.library.Typed) (earlier : ∀ state ∈ p.library.states, state.name.first < p.file.first)
    (library : RoutineLibrary) (members : library.effects = ApplicationPackageCalls.completedEnvironment p.library)
    (localOn : library.environment.LocalOn library.effects) (slots : PackageNative.ProcedureSlots p.library library)
    (kind : BodyKind) (assigned output : Bool)
    (accepted : (mainScan p.file kind (bodyEntry p.file read assigned output) p.library).scan.position ≠ 0) :
    let start := bodyEntry p.file read assigned output
    let env : Statements.Environment := ⟨final.functions, final.procedures, library⟩
    ∃ code, BlockAt p.file start p.library env (mainScan p.file kind start p.library) code kind := by
  let start := bodyEntry p.file read assigned output
  let scope := statementScope p.file start p.library
  let input := applicationOf (bodyOf start)
  let raw := statementMachine p.file (Adapter.contextOf start) (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
  let static := final.functions.bodies (initialState p.library.stateSchema)
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies scope.catalog static
  let machine := statementMachine p.file (Adapter.contextOf start) tables
  let after := kind.invoke machine scope input .endOnly true
  obtain ⟨same, matched⟩ := source.statementTables library members localOn slots (initialState p.library.stateSchema) assigned output
  have equal : mainScan p.file kind start p.library = after := by
    unfold mainScan statementTail
    rw [show CatalogOperands.fileAt p.file p.file.prefixBytes = p.file from ite_eq_left rfl]
    exact kind.rebind raw scope same input .endOnly true
  have positive : after.scan.position ≠ 0 := equal ▸ accepted
  have frame := source.statementFrame typed earlier assigned output
  obtain ⟨code, anchored, original, _, binders, _, selectedCalls⟩ := statement_reading frame valid tables kind positive
  have calls := matched.block selectedCalls
  have selected : tables scope.catalog = static := ControlNative.Ordinary.atCatalog_selected ..
  change Composition p.file scope.ctx scope.catalog (tables scope.catalog) localLayout
    (initializerLengths p.file.prefixBytes scope.ctx) input code after at original
  have readers : Statements.ReaderFacts p.file scope.ctx scope.catalog (tables scope.catalog)
    (initializerLengths p.file.prefixBytes scope.ctx) := (frame.entry valid tables).readers
  rw [selected] at original readers
  exact ⟨code, equal.symm ▸ (show BlockAt p.file start p.library _ after code kind from ⟨anchored, original, binders, calls, readers⟩)⟩

theorem mainLayout (schema : StateSchema) (analysis : Integer.Analysis) : localLayout.Context schema analysis := by
  constructor
  · exact (localLayout_context analysis).unique
  · intro _ _ _ absent; cases absent
  · intro _ _ _ _ _ absent; cases absent
  · intro _ _ absent; cases absent

/-- The one recovered block discharges its obligations on every syntactic
branch and executes on the actual initialized Main store and process input. -/
theorem BlockAt.execute {file start info env after code kind} (block : BlockAt file start info env after code kind)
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

end Silver.ScalarFunctions.Initializers.MainPhysical
