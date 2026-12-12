module

public import Silver.ProtectedEnvironmentReached
public import Silver.ProtectedCurrentSafety

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.EnvironmentTrace
open ScalarFunctions ScalarFunctions.Occurrence.Mixed.PackageBody ScalarProcedures

/-- Ordinary execution may change ordinary globals between acquisitions.
Each record therefore retains the precise incoming frame, as well as the
world, actual arguments and result of this particular acquisition. -/
structure Acquisition where
  caller : Locking.Caller
  before : Frame
  world : World
  request : Request
  result : Observation

def Acquisition.corresponds (a : Acquisition) (body : Body) : Visit → Prop
  | .getter id before args value =>
    a.before = before ∧ a.world = .static ∧ a.request = ⟨id, args⟩ ∧
    (∃ sig, body.signature = .function sig) ∧ a.result.store = before ∧
    a.result.returned.outputs.headD (.integer 0) = value
  | .procedure id before args world observed =>
    a.before = before ∧ a.world = world ∧ a.request = ⟨id, args⟩ ∧
    (∃ sig, body.signature = .procedure sig) ∧ a.result = observed

end Silver.Packages.ProtectedObjects.EnvironmentTrace

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading.ActionTable
open Packages ProtectedObjects EnvironmentTrace Occurrence.Mixed.PackageBody
open ExpressionFunctions ExpressionFunctions.PackageNative

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {reading : Reading ctx sources}

/-- Bind an acquisition to the exact source slot, action interpreter and
whole package invariant. Both schemas describe this same observation. -/
structure Acquired (table : reading.ActionTable) (caller : Locking.Caller) (visit : Visit)
    (a : Acquisition) : Prop where
  owner : a.caller = caller
  edge : Locking.Direct reading.metadata caller a.request.identity
  site : ∃ body, lookupRoutine table.operations a.request.identity = some body ∧ a.corresponds body visit
  allowed : a.world.Fits
  before : reading.program.body.info.stateSchema.Fits a.before
  typed : a.request.Fits table.operations
  step : ActionAt reading.program.specification.info.stateSchema a.world table.operations a.before a.request a.result
  full : ActionAt reading.program.body.info.stateSchema a.world table.operations a.before a.request a.result

private theorem both_steps (table : reading.ActionTable) {world before request}
    (permitted : ScalarProcedures.World.Fits world)
    (fits : reading.program.body.info.stateSchema.Fits before) (args : Request.Fits table.operations request) :
    ∃ result, ActionAt reading.program.specification.info.stateSchema world table.operations before request result ∧
      ActionAt reading.program.body.info.stateSchema world table.operations before request result := by
  obtain ⟨_, _, one, two, _⟩ := table.package_histories permitted fits [request]
    (fun _ member => (List.mem_singleton.mp member).symm ▸ args)
  cases one with
  | call step tail =>
    cases two with
    | call full => exact ⟨_, step, full⟩

/-- Both the final Main function prefix and the final ordinary prefix
represent the same getter slot. The interpreter result is forced by the
successful evaluation in that prefix. -/
theorem acquire_getter (table : reading.ActionTable) {p : Prefix}
    (ready : PrefixFacts reading.program.body.info p reading.original.inventory.library)
    {caller id before args value} {f : PackageFunction}
    (edge : Locking.Direct reading.metadata caller id)
    (positive : 0 < id) (within : id ≤ reading.metadata.protectedRoutineCount)
    (fits : reading.program.body.info.stateSchema.Fits before)
    (found : p.routines[id - 1]? = some (some f)) (typed : ArgumentsFit f.signature.formals args)
    (ran : f.run before args = some value) :
    ∃ a, table.Acquired caller (.getter id before args value) a := by
  obtain ⟨body, selected⟩ := (table.locked_iff id).mp (decide_eq_true ⟨positive, within⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  change p.routines[k]? = some (some f) at found
  have slot := (ready.slots k _ found).2.2
  have kind : body.signature = .function f.signature := (table.signature_effects selected).2.1.trans slot
  have inputs : Request.Fits table.operations ⟨k + 1, args⟩ :=
    ⟨body, selected, by rw [kind]; exact typed⟩
  obtain ⟨result, step, full⟩ := table.both_steps ScalarProcedures.World.static_fits fits inputs
  obtain ⟨_, same, _, _, getter⟩ := table.dispatch step
  cases Option.some.inj (same.symm.trans selected)
  obtain ⟨returned, unchanged⟩ := getter f.signature kind
  have actual := Option.some.inj (ran.symm.trans (ready.agrees k f found before fits args typed))
  exact ⟨⟨caller, before, .static, ⟨k + 1, args⟩, result⟩, rfl, edge,
    ⟨body, selected, rfl, rfl, rfl, ⟨_, kind⟩, unchanged, returned.symm.trans actual.symm⟩,
    ScalarProcedures.World.static_fits, fits, inputs, step, full⟩

/-- The protected procedure entry is the original capture/dispatch adapter.
Its returned store and output tuple agree with the ones used at copy-back. -/
theorem acquire_procedure (table : reading.ActionTable) {caller id before args world}
    {observed : Observation} {entry : ProcedureEntry}
    (edge : Locking.Direct reading.metadata caller id)
    (locked : Locking.holds reading.metadata (.routine id) = true)
    (fits : reading.program.body.info.stateSchema.Fits before)
    (found : reading.original.inventory.library.procedureAt id = some entry)
    (permitted : ScalarProcedures.World.Fits world)
    (typed : ArgumentsFit (ScalarProcedures.inputTypes entry.signature.formals) args)
    (ran : entry.run world before args = some (observed.store, observed.returned)) :
    ∃ a, table.Acquired caller (.procedure id before args world observed) a := by
  obtain ⟨body, selected⟩ := (table.locked_iff id).mp locked
  obtain ⟨_, _, _, _, source⟩ := table.selected selected
  have installed := source.installed.procedure.symm.trans found
  cases kind : body.signature with
  | function => simp only [Body.procedureEntry, kind, reduceCtorEq] at installed
  | procedure sig =>
    rw [Body.procedureEntry, kind] at installed
    cases Option.some.inj installed
    have inputs : Request.Fits table.operations ⟨id, args⟩ :=
      ⟨body, selected, by rw [kind]; exact typed⟩
    obtain ⟨result, step, full⟩ := table.both_steps permitted fits inputs
    obtain ⟨_, same, _, dispatched, _⟩ := step.performed
    cases Option.some.inj (same.symm.trans selected)
    have equal : result = observed := by
      have pair := Option.some.inj (dispatched.symm.trans ran)
      cases result
      cases observed
      cases pair
      rfl
    exact ⟨⟨caller, before, world, ⟨id, args⟩, result⟩, rfl, edge,
      ⟨body, selected, rfl, rfl, rfl, ⟨sig, kind⟩, equal⟩, permitted, fits, inputs, step, full⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Reading.ActionTable
