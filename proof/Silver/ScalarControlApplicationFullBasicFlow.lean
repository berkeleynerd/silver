module

public import Silver.ProtectedApplicationBasicFlow

@[expose] public section

set_option maxRecDepth 4096

attribute [local irreducible] Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative.run

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Compose Predicate ApplicationPackages

/-- The call reader's domain comes from the enclosing cursor and tables,
before the application wrapper chooses any of its three branches. -/
theorem OriginalBody.Entry.procedureContext {file p scope before}
    (entry : OriginalBody.Entry (file := file) p scope before) :
    ProcedureCallNative.Context p.sources (p.site scope before).procedure := by
  let s := p.site scope before
  have ctx : s.ctx.model = scope.ctx := entry.model
  change ProcedureCallNative.Context p.sources ⟨file.text, s.ctx.model, scope.catalog, scope.procedures, before⟩
  rw [ctx]
  exact ⟨rfl, entry.scalarFlow, entry.readers.readers, entry.compatible, entry.path, entry.arrays,
    entry.mode, (entry.mode ▸ entry.ready.scalars).toBaseReady, entry.flags, entry.compatible.count,
    entry.locals, entry.library⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ControlNative ControlNative.Application

theorem getter_caller {file : OriginalFile} {s : BasicStatement.Site file} {value layout}
    (context : ProcedureCallNative.Context s.sources s.procedure)
    (caller : ProcedureCallNative.CallerFrame s.procedure layout) :
    ProcedureCallNative.CallerFrame {s.procedure with before := assigned (frame s) value} layout := by
  cases caller with
  | main first role names earlier => exact .main first role names earlier
  | closed role => exact .closed role
  | packageBody bound role declarations fields hidden =>
    exact .packageBody bound role declarations fields
      (getter_hidden (f := frame s) (value := value) context.base context.count declarations hidden)
  | protectedAction bound role declarations fields hidden =>
    exact .protectedAction bound role declarations fields
      (getter_hidden (f := frame s) (value := value) context.base context.count declarations hidden)

theorem procedure_caller {file : OriginalFile} {s : BasicStatement.Site file} {id after layout}
    (trace : ProcedureCallNative.CallTrace s.sources ⟨s.procedure, id, after⟩ (procedureBody s id after))
    (context : ProcedureCallNative.Context s.sources s.procedure)
    (caller : ProcedureCallNative.CallerFrame s.procedure layout) :
    ProcedureCallNative.CallerFrame
      {s.procedure with before := called (originalCalls s) (frame s) id after} layout := by
  cases caller with
  | main first role names earlier => exact .main first role names earlier
  | closed role => exact .closed role
  | packageBody bound role declarations fields hidden =>
    exact .packageBody bound role declarations fields (call_hidden trace context role declarations fields hidden)
  | protectedAction bound role declarations fields hidden =>
    exact False.elim (trace.header.not_protectedAction trace.originBound role)

end Silver.Packages.ProtectedObjects.ApplicationBasic

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate ApplicationPackages
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)
open Packages.ProtectedObjects

/-- Every successful branch of the current Application_Basic preserves the
full next-reader domain. The result includes the actual acquisition flag and
all native effects; only the enclosing permission is invariant. -/
theorem full_basic_result {file p scope before}
    (entry : OriginalBody.Entry (file := file) p scope before)
    (cv : Predicate.Native.ValidContext file.prefixBytes (p.native scope))
    (fv : Predicate.Native.ValidFlow (p.native scope) before.scan.facts)
    (accepted : (ApplicationBasic.read (p.site scope before)).scan.position ≠ 0) :
    let out := ApplicationBasic.read (p.site scope before)
    p.Entry scope out ∧ Predicate.Native.ValidFlow (p.native scope) out.scan.facts ∧
      out.allowProcedureCalls = before.allowProcedureCalls ∧ before.scan.position < out.scan.position := by
  let s := p.site scope before
  have context := entry.procedureContext
  have model : s.ctx.model = scope.ctx := entry.model
  have env : ScalarExpression.ValidEnvironment file.prefixBytes s.ctx.model.scalarNames := cv.2.2.1
  have ready : before.scan.FlowReady s.ctx.model := fv.2
  have original := ApplicationBasic.original s entry.bounded accepted
  change p.Entry scope (ApplicationBasic.read s) ∧
    Predicate.Native.ValidFlow (p.native scope) (ApplicationBasic.read s).scan.facts ∧
    (ApplicationBasic.read s).allowProcedureCalls = before.allowProcedureCalls ∧
      before.scan.position < (ApplicationBasic.read s).scan.position
  generalize ApplicationBasic.read s = out at original accepted ⊢
  cases original with
  | fallback fallthrough =>
    have live : s.read.scan.position ≠ 0 := accepted
    have source := (entry.basicSource live).1
    rw [ApplicationBasic.original_body_copy source]
    have same : basic p scope before = s.read := by
      change {s.read with allowProcedureCalls := before.allowProcedureCalls} = s.read
      have flag : s.read.allowProcedureCalls = before.allowProcedureCalls := source.fields.1
      rw [← flag]
    have returned := basic_result entry (show (basic p scope before).scan.position ≠ 0 from live)
    rw [same] at returned
    exact ⟨returned.2.1, Ordinary.basicNativeFlow entry cv fv live, source.fields⟩
  | getter guard assignment target call source value allowed progress valid =>
    have domain := ApplicationBasic.getter_domain ⟨context.compatible, context.within⟩ allowed
    have legal := domain.2
    change ReaderDomain s.ctx.model _ at legal
    rw [model] at legal
    have next : p.Entry scope (ApplicationBasic.assigned (ApplicationBasic.frame s)
        ((ApplicationBasic.originalCalls s).getter (ApplicationBasic.frame s).rhs (ApplicationBasic.frame s).kind)) :=
      {entry with
        started := Nat.le_trans entry.started (Nat.le_of_lt progress)
        bounded := domain.1
        compatible := legal.cells
        path := legal.path
        caller := ApplicationBasic.getter_caller context entry.caller}
    exact ⟨next, ⟨domain.2.path, ApplicationBasic.getter_flowReady env ready allowed⟩, rfl, progress⟩
  | procedure guard assignment permission id after head acquired start parsed entries checked source progress =>
    have trace := ApplicationBasic.procedure_trace s permission head entry.started entry.bounded source progress
    have domain := call_domain trace context entry.caller
    have legal := domain.2
    change ReaderDomain s.ctx.model _ at legal
    rw [model] at legal
    have next : p.Entry scope (ApplicationBasic.called (ApplicationBasic.originalCalls s) (ApplicationBasic.frame s) id after) :=
      {entry with
        started := Nat.le_trans entry.started (Nat.le_of_lt progress)
        bounded := domain.1
        compatible := legal.cells
        path := legal.path
        caller := ApplicationBasic.procedure_caller (s := s) (id := id) (after := after)
          (layout := p.layout) trace context entry.caller}
    exact ⟨next, ⟨domain.2.path, call_flowReady trace context entry.caller env ready⟩, rfl, progress⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
