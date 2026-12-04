module

public import Silver.ScalarBasicStatementComposition
public import Silver.ScalarControlOrdinaryChoices
public import Silver.ScalarControlProcedureTables

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate PackageBindings ApplicationPackages Packages ControlBlocks

/-- Within one ordinary body, only nested loops replace the scalar-name
table. The immutable seed provides the original dynamic name offsets and
every other native Body_Context field at all recursive call sites. -/
structure OriginalBody (file : OriginalFile) where
  root : Predicate.Native.Context
  sources : ArrayWriteNative.Sources file
  layout : FrameLayout

def OriginalBody.native {file} (p : OriginalBody file) (scope : Scope) : Predicate.Native.Context :=
  {p.root with scalarNames := scope.ctx.scalarNames}

def OriginalBody.site {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) :
    BasicStatement.Site file := ⟨p.sources, p.native scope, scope.catalog, scope.procedures, before⟩

def OriginalBody.bodyScope {file} (p : OriginalBody file) (catalog : Visibility.Catalog)
    (procedures : ProcedureBindings.Metadata) : Scope := ⟨file.prefixBytes, p.root.model, catalog, procedures⟩

theorem OriginalBody.root_model {file} (p : OriginalBody file) (catalog procedures) :
    (p.native (p.bodyScope catalog procedures)).model = (p.bodyScope catalog procedures).ctx := rfl

theorem OriginalBody.loop_model {file} (p : OriginalBody file) {scope : Scope}
    (same : (p.native scope).model = scope.ctx) (names : ScalarExpression.Environment) :
    (p.native {scope with ctx := {scope.ctx with scalarNames := names}}).model =
      {scope.ctx with scalarNames := names} :=
  congrArg (fun outer : ParseContext => {outer with scalarNames := names}) same

noncomputable def OriginalBody.condition {file} (p : OriginalBody file) (scope : Scope)
    (position : Nat) (facts : ActiveFlow) : Guard.Result :=
  (NativeInput.callsAt file scope.ctx scope.catalog NativeInput.ordinary facts scope.ctx.flow
    (p.sources.bodies scope.catalog) (p.sources.lengths [] scope.ctx)).boolean position

noncomputable def OriginalBody.link {file} (p : OriginalBody file) (recursive : Calls) : Calls :=
  {recursive with condition := p.condition, basic := fun scope before => (p.site scope before).read}

def OriginalBody.Decode {file} (p : OriginalBody file) (scope : Scope) (before after : ApplicationScan) :=
  ∃ code, Composition file scope.ctx scope.catalog (p.sources.bodies scope.catalog) p.layout
    (p.sources.lengths [] scope.ctx) before code after ∧ code.LoopScopes scope.ctx ∧
    code.LocalBinders p.layout ∧
    ((before.allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])) →
      code.NoProcedures)

def OriginalBody.Traits {file} (p : OriginalBody file) (scope : Scope) (permission : Bool) (code : Block) : Prop :=
  code.LoopScopes scope.ctx ∧ code.LocalBinders p.layout ∧
    ((permission = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])) → code.NoProcedures) ∧
    scope.tables.selectedBlock code

abbrev OriginalBody.Reading {file} (p : OriginalBody file) (scope : Scope) (flag : Bool) (before after : ApplicationScan) :=
  BlockReading file scope (p.sources.bodies scope.catalog) p.layout (p.sources.lengths [] scope.ctx) (p.Traits scope flag) before after

theorem OriginalBody.Reading.decode {file p scope before after}
    (reading : OriginalBody.Reading (file := file) p scope before.allowProcedureCalls before after) :
    p.Decode scope before after := by
  obtain ⟨code, original, scopes, binders, disabled, _⟩ := reading.decoded
  exact ⟨code, original, scopes, binders, disabled⟩

theorem OriginalBody.Reading.calls {file p scope flag before after env}
    (reading : OriginalBody.Reading (file := file) p scope flag before after) (tables : scope.tables.Matches env) :
    ∃ code, Composition file scope.ctx scope.catalog (p.sources.bodies scope.catalog) p.layout
      (p.sources.lengths [] scope.ctx) before code after ∧ code.LoopScopes scope.ctx ∧ code.LocalBinders p.layout ∧
      ((flag = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])) → code.NoProcedures) ∧
      code.CallsMatch env := by
  obtain ⟨code, original, scopes, binders, disabled, selected⟩ := reading.decoded
  exact ⟨code, original, scopes, binders, disabled, tables.block selected⟩

/-- Raw entry facts for the original caller, its expression and length
readers and its active store layout. No checked statement is an input. -/
structure OriginalBody.Entry {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) : Prop where
  text : scope.text = file.prefixBytes
  model : (p.native scope).model = scope.ctx
  mode : scope.ctx.elaborating = false
  ready : ReachedContext (file := file) scope.ctx scope.ctx.flow (p.sources.bodies scope.catalog)
    (p.sources.lengths [] scope.ctx)
  scalarFlow : p.sources.model [] scope.ctx = scope.ctx.flow
  arrays : scope.ctx.ArraysReady file.prefixBytes
  started : file.first ≤ before.scan.position
  bounded : before.scan.position ≤ file.prefixBytes.length + 1
  compatible : ScalarMetadata.OverlayCompatible scope.ctx.scalarNames scope.ctx.declarationCount before.scan.facts
  path : before.scan.facts.path.Bounded
  flags : scope.ctx.booleanNames.length ≤ BooleanBindings.maxBindings
  locals : ProcedureBindings.ValidMetadata file.text.bytes scope.procedures
  library : scope.catalog.library.Typed
  caller : ProcedureCallNative.CallerFrame (p.site scope before).procedure p.layout

theorem OriginalBody.Entry.readers {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before) :
    Statements.ReaderFacts file scope.ctx scope.catalog (p.sources.bodies scope.catalog) (p.sources.lengths [] scope.ctx) := by
  refine ⟨?_, (entry.mode ▸ entry.ready.scalars).toBaseReady, entry.flags, entry.mode⟩
  unfold reachedSource
  exact reachedDepth_valid entry.ready _

theorem OriginalBody.Entry.basicSource {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (accepted : ((p.site scope before).read).scan.position ≠ 0) :
    let s := p.site scope before
    BasicStatement.Original s s.read ∧ ProcedureCallNative.Context p.sources s.procedure := by
  let s := p.site scope before
  have ctx : s.ctx.model = scope.ctx := entry.model
  have ready : s.text.Ready := by
    change (TextAssignment.Site.mk s.ctx.model before scope.catalog (p.sources.bodies scope.catalog)
      (p.sources.lengths [] s.ctx.model) : TextAssignment.Site file).Ready
    rw [ctx]
    exact ⟨entry.ready, entry.compatible, entry.path, entry.started, entry.bounded⟩
  have flow : s.sources.model [] s.ctx.model = s.ctx.model.flow := ctx ▸ entry.scalarFlow
  have arrays : s.ctx.model.ArraysReady file.prefixBytes := ctx ▸ entry.arrays
  have result := BasicStatement.of_success s ready flow arrays accepted
  refine ⟨result, ?_⟩
  change ProcedureCallNative.Context p.sources ⟨file.text, s.ctx.model, scope.catalog, scope.procedures, before⟩
  rw [ctx]
  exact ⟨rfl, entry.scalarFlow, entry.readers.readers, entry.compatible, entry.path, entry.arrays,
    entry.mode, (entry.mode ▸ entry.ready.scalars).toBaseReady, entry.flags, entry.compatible.count,
    entry.locals, entry.library⟩

theorem OriginalBody.Entry.basicReading {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (accepted : ((p.site scope before).read).scan.position ≠ 0) :
    p.Reading scope before.allowProcedureCalls before (p.site scope before).read ∧
    (p.site scope before).read.allowProcedureCalls = before.allowProcedureCalls ∧
      before.scan.position < (p.site scope before).read.scan.position := by
  let s := p.site scope before
  have ctx : s.ctx.model = scope.ctx := entry.model
  obtain ⟨result, environment⟩ := entry.basicSource accepted
  obtain ⟨code, read, scopes, binders, disabled, selected⟩ := selected_leaf result environment entry.caller
  refine ⟨⟨code, ?_, ?_, binders, disabled, ?_⟩, result.fields⟩
  · change Composition file s.ctx.model scope.catalog (p.sources.bodies scope.catalog) p.layout
      (p.sources.lengths [] s.ctx.model) before code (p.site scope before).read at read
    rw [ctx] at read
    exact read
  · exact ctx ▸ scopes
  · change (ProcedureTables.mk scope.procedures scope.catalog.library s.ctx.model.arrayTypes scope.catalog.role).selectedBlock code at selected
    rw [ctx] at selected
    exact selected

theorem OriginalBody.Entry.basic {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (accepted : ((p.site scope before).read).scan.position ≠ 0) :
    p.Decode scope before (p.site scope before).read ∧
    (p.site scope before).read.allowProcedureCalls = before.allowProcedureCalls ∧
      before.scan.position < (p.site scope before).read.scan.position := by
  obtain ⟨reading, fields⟩ := entry.basicReading accepted
  exact ⟨OriginalBody.Reading.decode reading, fields⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
