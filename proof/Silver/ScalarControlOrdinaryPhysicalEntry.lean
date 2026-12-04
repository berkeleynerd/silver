module

public import Silver.ScalarInitializerBodyPhysicalFrame
public import Silver.ScalarControlCheckedTrace
public import Silver.ScalarControlOrdinarySourceBody
public import Silver.ScalarControlPhysicalLoopBounds
public import Silver.ScalarControlBasicNativeFlow

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Compose Predicate ApplicationPackages Initializers Initializers.MainPhysical ConditionNative.Reached

abbrev PhysicalLengths {file} (p : OriginalBody file) := ∀ c, p.sources.lengths [] c = initializerLengths file.prefixBytes c

def WorkerSite {file} (w : PhysicalWorkers) (p : OriginalBody file) (key : Invocation) : Prop :=
  BodyWorkerFrame w file (p.native key.scope) key.scope.catalog (p.sources.bodies key.scope.catalog) key.before.scan.facts

abbrev WorkerTrace {file} (w : PhysicalWorkers) (p : OriginalBody file) :=
  SourceTree.CheckedTrace (sourceStep p) (WorkerSite w p)

def ReturnedWorkers {file} (w : PhysicalWorkers) (p : OriginalBody file) (key : Invocation) (after : ApplicationScan) : Prop :=
  Predicate.Native.ValidFlow (p.native key.scope) after.scan.facts ∧ SourceTree.CheckedFrom (sourceStep p) (WorkerSite w p) key

structure PhysicalEntry {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) : Prop where
  place : p.Local scope
  entry : p.Entry scope before
  family : BodyWorkerFamily w file p.root scope.catalog (p.sources.bodies scope.catalog)
  context : Predicate.Native.ValidContext file.prefixBytes (p.native scope)
  flow : Predicate.Native.ValidFlow (p.native scope) before.scan.facts

theorem PhysicalEntry.workers {file w p scope before} (s : PhysicalEntry (file := file) w p scope before) :
    BodyWorkerFrame w file (p.native scope) scope.catalog (p.sources.bodies scope.catalog) before.scan.facts :=
  s.family scope.ctx.scalarNames before.scan.facts s.context s.flow

def WorkerCalls {file} (w : PhysicalWorkers) (p : OriginalBody file) (run : BodyReader) : Prop :=
  ∀ routine scope before, PhysicalEntry w p scope before → routine.Selected scope before →
    (run routine scope before).scan.position ≠ 0 → ReturnedWorkers w p ⟨routine, scope, before⟩ (run routine scope before)

/-- Every basic form uses the complete input for its native scalar, Boolean
and formal-argument reads and preserves the full native successor flow. -/
theorem basicNativeFlow {file p scope before}
    (entry : OriginalBody.Entry (file := file) p scope before)
    (cv : Predicate.Native.ValidContext file.prefixBytes (p.native scope))
    (fv : Predicate.Native.ValidFlow (p.native scope) before.scan.facts)
    (success : ((p.site scope before).read).scan.position ≠ 0) :
    Predicate.Native.ValidFlow (p.native scope) (p.site scope before).read.scan.facts := by
  obtain ⟨actual, environment⟩ := entry.basicSource success
  let s := p.site scope before
  have env : ScalarExpression.ValidEnvironment file.prefixBytes s.ctx.model.scalarNames := cv.2.2.1
  have ready : before.scan.FlowReady s.ctx.model := fv.2
  obtain ⟨path, flow⟩ : (s.read.scan.facts.path.Bounded ∧ s.read.scan.FlowReady s.ctx.model) := by
    cases actual with
    | basic step => exact ⟨(basic_domain step ⟨environment.compatible, environment.within⟩).2.path, basic_flowReady step env ready⟩
    | procedure call => exact ⟨(procedure_domain call environment entry.caller).2.path, procedure_flowReady call environment entry.caller env ready⟩
  exact ⟨path, flow⟩

theorem guardNativeFlows {file} {p : OriginalBody file} {scope before} {lib : PhysicalLibrary}
    (entry : p.Entry scope before) (lengths : PhysicalLengths p)
    (frame : BodyWorkerFrame lib.toPhysicalWorkers file (p.native scope) scope.catalog (p.sources.bodies scope.catalog) before.scan.facts)
    (q : Nat) (first : file.first ≤ q) (bound : q ≤ file.prefixBytes.length + 1) :
    let raw := p.condition scope q before.scan.facts
    Predicate.Native.ValidFlow (p.native scope) raw.1.whenTrue ∧ Predicate.Native.ValidFlow (p.native scope) raw.1.whenFalse := by
  have ret := (frame.returns NativeInput.ordinary (Or.inl ⟨rfl, rfl⟩) True.intro q first bound).2
  unfold OriginalBody.condition
  rw [lengths scope.ctx]
  rw [entry.model] at ret
  exact ret

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
