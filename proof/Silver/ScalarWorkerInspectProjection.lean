module

public import Silver.ScalarWorkerInspectNative

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.InspectNative
open Compose PackageBindings ApplicationUnits ApplicationPackageDeclarations ApplicationPackageBodies
open ScalarFunctions.Initializers.MainPhysical.Application

set_option maxRecDepth 100000
set_option maxHeartbeats 300000

variable {ctx : CurrentTools.Context} {sources : Bundle}

private theorem retained {calls : UnitCalls} {text exports info outer}
    (started : startUnit calls text exports info = .continued outer) :
    outer.info.protectedRoutineCount = info.protectedRoutineCount := by
  dsimp only [startUnit] at started
  split at started
  · contradiction
  · split at started
    · contradiction
    · cases started
      rfl

/-- The original declaration and body readers agree on the number of
protected actions. Coverage by one or two single-target workers therefore
precludes the scalar selector even before any task suffix is consumed. -/
theorem exclusive (s : Admission.Start ctx sources) (a : StaticTasks.Inventory ctx sources) : False := by
  have entered : s.first = a.original.first :=
    SpecificationStart.loop.inj (s.entered.symm.trans a.original.entered)
  have same : s.spec = a.original.spec := by
    rw [← s.declared, entered]
    exact a.original.declared
  have count : a.original.completed.info.protectedRoutineCount = 3 :=
    (a.original.body.scopes.2.trans (retained a.original.started)).trans (by rw [← same]; exact s.three)
  have covered := a.called
  rw [count] at covered
  have subset : List.range 3 ⊆ (a.original.workers.map fun w => w.target - 1) := by
    intro j member
    obtain ⟨i, found⟩ := StaticTasks.targeted_all covered (j + 1) (Nat.succ_pos _) (List.mem_range.mp member)
    exact List.mem_map.mpr ⟨_, List.get_mem _ i, by rw [found, Nat.add_one_sub_one]⟩
  have size := (List.nodup_range (n := 3)).length_le_of_subset subset
  rw [List.length_range, List.length_map] at size
  have := a.count
  omega

private theorem charge_iff {α β : Type} (ctx : CurrentTools.Context) (sources : Bundle)
    (bounded : sources.Representable)
    (f : PLift sources.Valid → Option α) (g : PLift sources.Valid → Option β) (a : α) (b : β)
    (same : ∀ ok, f ok = some a ↔ g ok = some b) :
    charge ctx sources bounded f = some a ↔ charge ctx sources bounded g = some b := by
  unfold charge
  split
  · dsimp only
    split
    · cases ApplicationAdmission.chargeUnits (ctx.callbacks sources bounded) sources
        ApplicationAdmission.originalKinds maxConcatenations
      · simp
      · exact same _
    · simp
  · simp

private theorem choose_iff (ok : PLift sources.Valid)
    (scalar : Admission.Start ctx sources → Answer ctx sources)
    (other : StaticTasks.InspectNative.Declared ctx sources → StaticTasks.InspectNative.Answer ctx sources)
    (a : StaticTasks.Inventory ctx sources) :
    choose ctx sources ok scalar other = some (.inl a) ↔
      StaticTasks.InspectNative.declareWorkers ok other = some a := by
  dsimp only [choose, StaticTasks.InspectNative.declareWorkers]
  split <;> rename_i first entered <;> symm <;> split <;> rename_i _ otherStart <;>
    rw [entered] at otherStart <;> cases otherStart
  · simp
  · symm
    split
    · simp
    · split
      · simp
      · rename_i present
        split
        · rename_i three
          exact (exclusive ⟨ok.down, first, _, entered, rfl, present, three⟩ a).elim
        · split <;> simp

/-- Both directions retain the same typed inventory. All previous static
and periodic acceptance and discharge theorems apply on this projection. -/
theorem dispatch_static (bounded : sources.Representable) (a : StaticTasks.Inventory ctx sources) :
    Admission.dispatch ctx sources bounded = some (.inl a) ↔ StaticTasks.inspect ctx sources bounded = some a := by
  rw [← dispatch_eq, ← StaticTasks.InspectNative.run_eq]
  exact charge_iff ctx sources bounded
    (fun ok => choose ctx sources ok (selection.scalar.exec (native ctx sources))
      (selection.other.exec ctx sources bounded))
    (fun ok => StaticTasks.InspectNative.declareWorkers ok (selection.other.exec ctx sources bounded))
    (.inl a) a (fun ok => choose_iff ok _ _ a)

end Silver.Packages.ProtectedObjects.ScalarWorkers.InspectNative
