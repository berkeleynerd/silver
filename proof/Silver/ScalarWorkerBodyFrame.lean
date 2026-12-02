module

public import Silver.ScalarWorkerBasicStatements
public import Silver.ScalarWorkerLoopStatements
public import Silver.ScalarControlOrdinaryPhysicalEntry

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached ControlNative
open ApplicationPackages ScalarReadEffects

/-- Extract the exact frame used by the enclosing body. The original scope
supplies the data and its native entry supplies the preconditions, before
any scanner branch succeeds or fails. -/
theorem OperandFrame.ofBody {file} (r : OperandFrame file) {lib : PhysicalLibrary}
    (frame : BodyWorkerFrame lib.toPhysicalWorkers file r.context r.catalog r.bodies r.facts)
    (empty : r.cells = ArrayBindings.InitializerCells.ofList []) (flow : r.model = r.context.model.flow)
    (grammar : r.lengths = initializerLengths file.prefixBytes r.context.model)
    {p} (first : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (mask : (⟨r.policy.mask.first, r.policy.mask.after⟩ : Named.NameState).Valid file.prefixBytes)
    (watch : WatchedObject.Typed r.policy.watch) : r.Agreement lib := by
  have domain := (frame r.policy mask watch p first bound).1
  refine ⟨?_, domain.2.2.1, ?_⟩
  · unfold OperandFrame.inputs
    rw [empty]
    exact domain.1
  · intro q start bounded
    unfold OperandFrame.inputs OperandFrame.reference
    rw [empty, flow, grammar]
    exact (frame r.policy mask watch q start bounded).2

theorem statement_frame {file} (s : BasicStatement.Site file) {lib : PhysicalLibrary}
    (frame : BodyWorkerFrame lib.toPhysicalWorkers file s.ctx s.catalog (s.sources.bodies s.catalog) s.before.scan.facts)
    (grammar : s.sources.lengths [] s.ctx.model = initializerLengths file.prefixBytes s.ctx.model)
    (first : file.first ≤ s.before.scan.position) (bounded : s.before.scan.position ≤ file.prefixBytes.length + 1)
    (policy : NativeInput.Policy) (mask : (⟨policy.mask.first, policy.mask.after⟩ : Named.NameState).Valid file.prefixBytes)
    (watch : WatchedObject.Typed policy.watch) : (statementFrame s policy).Agreement lib :=
  (statementFrame s policy).ofBody frame rfl rfl grammar first bounded mask watch

theorem basic_from_frame {file} (s : BasicStatement.Site file) {lib : PhysicalLibrary}
    (frame : BodyWorkerFrame lib.toPhysicalWorkers file s.ctx s.catalog (s.sources.bodies s.catalog) s.before.scan.facts)
    (model : s.sources.model [] s.ctx.model = s.ctx.model.flow)
    (grammar : s.sources.lengths [] s.ctx.model = initializerLengths file.prefixBytes s.ctx.model)
    (first : file.first ≤ s.before.scan.position) (bounded : s.before.scan.position ≤ file.prefixBytes.length + 1) :
    basicRead lib.toPhysicalWorkers s = s.read := by
  have original := statement_frame s frame grammar first bounded NativeInput.ordinary (Or.inl ⟨rfl, rfl⟩) trivial
  have calls : Procedure.Calls lib s := by
    refine ⟨original, fun p f => ?_⟩
    exact statement_frame s frame grammar first bounded _ (Or.inl ⟨rfl, rfl⟩)
      (ProcedureCallNative.payload_watch_typed (c := s.ctx) rfl original.valid.1 original.valid.2.1
        (ProcedureCallNative.originalRead s.sources) p f)
  exact basic_statement s lib model first bounded calls (statement_frame s frame grammar first bounded
    indexPolicy (Or.inl ⟨rfl, rfl⟩) trivial)

theorem loop_from_frame {file} (s : Loop.Site file) (c : Predicate.Native.Context) {lib : PhysicalLibrary}
    (frame : BodyWorkerFrame lib.toPhysicalWorkers file c s.catalog s.bodies s.before.scan.facts)
    (model : c.model = s.ctx) (grammar : s.lengths = initializerLengths file.prefixBytes s.ctx)
    (first : file.first ≤ s.before.scan.position) (bound : s.before.scan.position ≤ file.prefixBytes.length + 1)
    (scanner : Loop.Scanner) : loopHeader lib.toPhysicalWorkers c scanner s = Loop.read scanner s := by
  apply loop_header lib c scanner s model first bound
  intro allowed
  apply (loopFrame c s).ofBody frame rfl (congrArg ParseContext.flow model.symm)
    (by change s.lengths = initializerLengths file.prefixBytes c.model; rwa [model]) first bound
    (Or.inr (Loop.binder_valid allowed)) trivial

theorem guard_from_frame {file} (p : Ordinary.OriginalBody file) (scope : Ordinary.Scope) (f : ActiveFlow) {lib : PhysicalLibrary}
    (frame : BodyWorkerFrame lib.toPhysicalWorkers file (p.native scope) scope.catalog (p.sources.bodies scope.catalog) f)
    (model : (p.native scope).model = scope.ctx) (grammar : Ordinary.PhysicalLengths p)
    (q : Nat) (first : file.first ≤ q) (bound : q ≤ file.prefixBytes.length + 1) :
    (scalar lib.toPhysicalWorkers file.prefixBytes (p.native scope)).boolean scope.ctx q f scope.catalog =
      p.condition scope q f := by
  have same := (frame NativeInput.ordinary (Or.inl ⟨rfl, rfl⟩) trivial q first bound).2.2.1
  unfold Ordinary.OriginalBody.condition
  rw [grammar scope.ctx]
  rw [model] at same
  exact same

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
