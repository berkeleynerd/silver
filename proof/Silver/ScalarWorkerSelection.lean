module

public import Silver.ScalarWorkerPipeline
public import Silver.ProtectedToolRoute
public import Silver.ApplicationAdmissionBudget

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
open ApplicationUnits ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools (Context)
open CurrentTools.Protected.Driver

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

variable {ctx : Context} {sources : Bundle} {bounded : sources.Representable}
  {host : Host} {a : Inventory ctx sources}

/-- A success on either arm has passed the common charge loop. The
remaining allowance from each original unit is the input to the next. -/
structure Budget (ctx : Context) (sources : Bundle) (bounded : sources.Representable) : Prop where
  size : (sources.unitSource .packageSpecification).length +
    (sources.unitSource .packageBody).length + (sources.unitSource .mainBody).length ≤ 4096
  alphabet : ctx.imports.allowedSource (sources.pool.take sources.used) = true
  charged :
    let calls := ctx.callbacks sources bounded
    let spec := calls.chargeUnit (sources.unitSource .packageSpecification) 63
    let impl := calls.chargeUnit (sources.unitSource .packageBody) spec.remaining
    let main := calls.chargeUnit (sources.unitSource .mainBody) impl.remaining
    spec.accepted = true ∧ impl.accepted = true ∧ main.accepted = true

theorem budget {result} (admitted : dispatch ctx sources bounded = some result) :
    Budget ctx sources bounded := by
  unfold dispatch at admitted
  split at admitted
  · rename_i layout
    dsimp only at admitted
    split at admitted
    · rename_i allowed
      have size := sources.complete_budget ⟨bounded, layout⟩
      refine ⟨Nat.le_trans (Nat.le_of_eq size.1) size.2, allowed, ?_⟩
      cases charged : ApplicationAdmission.chargeUnits (ctx.callbacks sources bounded)
          sources ApplicationAdmission.originalKinds Compose.maxConcatenations with
      | none => simp [charged] at admitted
      | some remaining =>
        rw [ApplicationAdmission.chargeUnits_three] at charged
        dsimp only at charged ⊢
        split at charged <;> try contradiction
        split at charged <;> try contradiction
        split at charged <;> try contradiction
        exact ⟨by assumption, by assumption, by assumption⟩
    · simp at admitted
  · contradiction

/-- The driver branches on the common worker count. Retain the parallel
list of private spans for both evidence readers and the ALI assessment.
Reconstruction pairs by ordinal, without a search by target or name. -/
structure Topology where
  shared : Gate.Inspection
  sites : List StaticTasks.ScalarReader.Sites

def Topology.workers (t : Topology) : List StaticTasks.ScalarReader.Worker :=
  t.shared.workers.zipWith (fun row sites => ⟨row, sites⟩) t.sites

def Inventory.topology (a : Inventory ctx sources) : Topology :=
  ⟨⟨a.original.finalInfo, a.original.workers.map (·.toWorker)⟩, a.original.workers.map (·.scalar)⟩

theorem Inventory.recover (a : Inventory ctx sources) : a.topology.workers = a.original.workers := by
  unfold Topology.workers topology
  generalize a.original.workers = rows
  induction rows with
  | nil => rfl
  | cons row tail ih => exact congrArg (List.cons row) ih

theorem Inventory.nonempty (a : Inventory ctx sources) : a.topology.shared.workers ≠ [] := by
  simp only [topology, ne_eq, List.map_eq_nil_iff]
  exact a.present

namespace Driver

def inspection (ctx : Context) (sources : Bundle) (bounded : sources.Representable) : Topology :=
  match dispatch ctx sources bounded with
  | some (.inl old) => ⟨⟨old.original.finalInfo, old.original.workers⟩, []⟩
  | some (.inr a) => a.topology
  | none => ⟨Gate.noTasks, []⟩

def command (ctx : Context) (sources : Bundle) (bounded : sources.Representable)
    (host : Host) (cmd : Gate.Command) :=
  Gate.selection.dispatch host cmd sources (ctx.answer sources bounded) (inspection ctx sources bounded).shared

theorem finite (reading : CurrentTools.Reading ctx sources) (host : Host) (cmd : Gate.Command) :
    command ctx sources reading.represented host cmd =
      (if cmd = .check then .checked else .compile (job host reading) [] (cmd == .run)) ∧
    Gate.Original (ctx.answer sources reading.represented) (inspection ctx sources reading.represented).shared
      (job host reading) [] ∧ routeWith (job host reading) [] = route (job host reading) := by
  refine ⟨?_, rfl, finite_route _⟩
  rw [command, Gate.Selection.dispatch, ite_eq_left reading.accepted]
  rfl

theorem worker (declined : (ctx.answer sources bounded).accepted = false)
    (admitted : dispatch ctx sources bounded = some (.inr a)) (host : Host) :
    Budget ctx sources bounded ∧ (inspection ctx sources bounded).workers = a.original.workers ∧
    Gate.Original (ctx.answer sources bounded) (inspection ctx sources bounded).shared
      (a.job host) a.topology.shared.workers ∧
    ∀ cmd, command ctx sources bounded host cmd =
      if cmd = .check then .checked else .compile (a.job host) a.topology.shared.workers (cmd == .run) := by
  have same : inspection ctx sources bounded = a.topology := by rw [inspection, admitted]
  refine ⟨budget admitted, same ▸ a.recover, ?_, ?_⟩
  · rw [Gate.Original, same, Gate.empty_test a.nonempty]
    exact ⟨rfl, rfl⟩
  intro cmd
  rw [command, Gate.Selection.dispatch, ite_eq_right (Bool.eq_false_iff.mp declined), same]
  simp only [Gate.selection, Gate.empty_test a.nonempty, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem rejected_iff (ctx : Context) (sources : Bundle) (bounded : sources.Representable)
    (host : Host) (cmd : Gate.Command) :
    command ctx sources bounded host cmd = .rejected ↔
      (ctx.answer sources bounded).accepted = false ∧ dispatch ctx sources bounded = none := by
  cases first : (ctx.answer sources bounded).accepted with
  | true =>
    simp only [command, Gate.Selection.dispatch, first, ↓reduceIte, Gate.Arguments.invoke]
    split <;> simp
  | false =>
    cases second : dispatch ctx sources bounded with
    | none =>
      simp [command, Gate.Selection.dispatch, first, inspection, second, Gate.selection,
        Gate.noTasks, Gate.CountTest.eval]
    | some choice =>
      cases choice with
      | inr a =>
        rw [(worker first second host).2.2.2 cmd]
        split <;> simp
      | inl old =>
        simp only [command, Gate.Selection.dispatch, first, inspection, second, Gate.selection,
          Gate.empty_test old.present, Bool.false_eq_true, ↓reduceIte, Gate.Arguments.invoke]
        split <;> simp

end Driver
end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
