module

public import Silver.ScalarWorkerExecution
public import Silver.ProtectedRoutineChecks

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.FunctionSource
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarProcedures (World)
open Initializers

/-- No callable scalar body precedes the worker function. Each protected
procedure still occupies its own ordinal in the package library. -/
theorem no_functions {info p library} (prior : PrefixFacts info p library)
    (locals : p.locals = []) (count : info.completed = 3)
    (procedures : ∀ id, 0 < id → id ≤ 3 → (info.routineAt id).kind = .procedure) :
    ∀ frame id, p.bodies frame id = none := by
  intro frame id
  cases id with
  | localFunction id =>
    cases id <;> simp only [Prefix.bodies, locals, List.getElem?_nil]
  | packageFunction id =>
    cases id with
    | zero => rfl
    | succ i =>
      simp only [Prefix.bodies]
      cases slot : p.routines[i]? with
      | none => rfl
      | some entry =>
        cases entry with
        | none => rfl
        | some f =>
          have bound := (List.getElem?_eq_some_iff.mp slot).1
          rw [prior.length, count] at bound
          have kind := (prior.slots i (some f) slot).1
          rw [procedures _ (by omega) (by omega)] at kind
          contradiction

/-- Invoke the partial interpreter at a fixed fitting frame. The proof
below shows that every possible invocation at the same arguments agrees
with this one, including executions overlapping a protected action. -/
def computation (schema : StateSchema) (body : Mixed.PackageBody.Body)
    (checks : List Predicate.Check) : Computation where
  signature := computeSignature
  run args := (body.run World.static (initialState schema) args).map Prod.snd
  checks := checks

def Independent (schema : StateSchema) (body : Mixed.PackageBody.Body) (f : Computation) : Prop :=
  ∀ args, ArgumentsFit f.signature.formals args →
    ∃ result, f.run args = some ⟨[result], []⟩ ∧ f.signature.result.Contains result ∧
      ∀ world frame, schema.Fits frame →
        body.run world frame args = some (frame, ⟨[result], []⟩)

private theorem singleton {values : List Value} (fit : ArgumentsFit [integer] values) :
    ∃ v, values = [v] ∧ integer.Contains v := by
  cases values with
  | nil => contradiction
  | cons v rest =>
    obtain ⟨value, empty⟩ := fit
    cases List.length_eq_zero_iff.mp empty.length_eq.symm
    exact ⟨v, rfl, value⟩

theorem independent {body : Mixed.PackageBody.Body} {schema : StateSchema} (checks : List Predicate.Check)
    (valid : schema.Valid) (signature : body.signature = .function computeSignature)
    (sound : body.Sound schema) (writes : body.WriteFrame) (locality : body.LocalOn schema)
    (readOnly : body.effects.writes = []) (empty : body.effects.cells = [])
    (external : ∀ world frame args, body.run world frame args = body.run World.static frame args)
    (silent : ∀ frame args out result, body.run World.static frame args = some (out,result) →
      result.events = []) :
    Independent schema body (computation schema body checks) := by
  intro args typed
  have legal : ArgumentsFit body.signature.inputTypes args := by
    rw [signature]
    exact typed
  have initial := initialState_fits valid
  obtain ⟨out, ⟨values,events⟩, ran, _, fit, _⟩ := sound _ World.static_fits _ initial args legal
  have quiet : events = [] := silent _ _ _ _ ran
  rw [signature] at fit
  obtain ⟨v, equal, value⟩ := singleton fit
  change values = [v] at equal
  subst values events
  refine ⟨v, ?_, value, ?_⟩
  · simp only [computation, ran, Option.map_some]
  · intro world frame fitting
    rw [external]
    obtain ⟨out', returned, ran', _, _⟩ := sound _ World.static_fits _ fitting args legal
    have same : EqualOn body.effects.cells (initialState schema) frame := by
      rw [empty]
      intro _ impossible
      cases impossible
    have equal := (locality _ World.static_fits _ _ initial fitting args legal same _ _ _ _ ran ran').1
    have kept : out' = frame := frame_ext (fun cell =>
      writes _ _ _ _ _ ran' cell (by simp only [readOnly, List.not_mem_nil, not_false_eq_true]))
    rw [ran', equal, kept]

/-- Function entry ignores the procedure world. The source scanner
restricts all statement sites, so this includes the complete event trace. -/
theorem private_body {w code file h s ready seeds env schema scan arm effects}
    (source : OrdinarySource.FullRoutineSource w code file h s ready seeds env schema scan arm effects)
    (kind : h.item.kind = .function) :
    let body := code.body file h s ready seeds env scan effects
    (∀ world frame args, body.run world frame args = body.run World.static frame args) ∧
    (∀ frame args out result, body.run World.static frame args = some (out,result) →
      result.events = []) := by
  constructor
  · intro world frame args
    simp only [RoutineCode.body, invocationState, kind, reduceCtorEq, ↓reduceIte]
  · intro frame args out result ran
    obtain ⟨start, finish, _, entered, walked, _, _, rfl⟩ := OrdinarySource.run_source ran
    have quiet := code.statements.silent_effects (source.original.silent kind)
      (source.original.noProcedures kind) walked
    simpa only [invocationState, kind, reduceCtorEq, ↓reduceIte, ActionRuntime.initializer_events entered]
      using quiet

end Silver.Packages.ProtectedObjects.ScalarWorkers.FunctionSource
