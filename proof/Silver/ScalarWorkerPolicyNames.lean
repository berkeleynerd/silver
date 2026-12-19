module

public import Silver.ScalarWorkerPolicyNamesMembers
public import Silver.ScalarWorkerPolicyExport

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open PackageBindings ApplicationUnits ApplicationPackageNames
open ScalarFunctions.Initializers.MainPhysical.Application CurrentTools.Protected
open CurrentTools.Protected.Driver (Job Host)

set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

namespace Report.Graph
open StaticTasks.Graph (separator taskSuffix actionSuffix)

def printedNames (u : Job) (s : Source) := names s (String.ofList ∘ Ali.spelling u)

private theorem folded (u : Job) (name : NameSpan) (c : Char)
    (low : 65 ≤ c.toNat) (high : c.toNat ≤ 90) : c ∉ Ali.spelling u name := by
  unfold Ali.spelling
  split
  · intro hit
    obtain ⟨b, _, same⟩ := List.mem_map.mp hit
    have code := congrArg Char.toNat same
    dsimp only [Char.ofNat] at code
    split at code
    · change lowercase b = c.toNat at code
      unfold lowercase at code
      split at code <;> omega
    · change 0 = c.toNat at code
      omega
  · simp

private inductive Group | unit | helper | action | worker

private def group : Entity → Group
  | .root => .unit
  | .function => .helper
  | .feed | .take | .publish => .action
  | .first | .second => .worker

private def identify (n : Names) (key : String) : Group :=
  if 'K' ∈ key.toList then .worker
  else if 'T' ∈ key.toList then .action
  else if key = n.base.libraryName then .unit else .helper

private theorem qualified (unit name : String) : unit ++ separator ++ name ≠ unit := by
  intro same
  have size := congrArg String.length same
  simp only [String.length_append, show separator.length = 2 by rfl] at size
  omega

/-- Only the generated suffixes contain uppercase letters. The ordinary
function has one more qualification than the package itself. -/
private theorem identify_name (u : Job) (s : Source) (e : Entity) :
    identify (printedNames u s) (e.name (printedNames u s) false) = group e := by
  have t (span : NameSpan) := folded u span 'T' (by decide) (by decide)
  have k (span : NameSpan) := folded u span 'K' (by decide) (by decide)
  cases e <;>
    simp [identify, group, Entity.name, printedNames, names, StaticTasks.Graph.names,
      show separator.toList = ['_', '_'] by rfl, show actionSuffix.toList = ['T', '_', '_'] by rfl,
      show taskSuffix.toList = ['T', 'K'] by rfl, t, k, qualified]

private theorem within_group (n : Names) (objectsApart : (objects n).Nodup)
    (a : n.base.action 2 ≠ n.base.action 1) (b : n.base.action 3 ≠ n.base.action 1)
    (c : n.base.action 3 ≠ n.base.action 2) (x y : Entity)
    (same : group x = group y) (equal : x.name n false = y.name n false) : x = y := by
  have workers : n.base.worker 1 ≠ n.base.worker 2 :=
    fun eq => (List.nodup_cons.mp (List.nodup_cons.mp objectsApart).2).1 (by simp [eq])
  cases x <;> cases y <;> first | rfl | cases same
  all_goals simp only [Entity.name, recipe, String.append_left_inj] at equal
  all_goals first | contradiction | exact (a equal.symm).elim | exact (b equal.symm).elim |
    exact (c equal.symm).elim | exact (workers equal.symm).elim

theorem owners {u : Job} {s : Source}
    (objectsApart : (objects (printedNames u s)).Nodup)
    (actions : ∀ i j : Nat, i < j → j < 3 →
      Ali.spelling u (s.info.routineAt (j + 1)).specName ≠
        Ali.spelling u (s.info.routineAt (i + 1)).specName) :
    Different (printedNames u s) := by
  let n := printedNames u s
  have apart (i j : Nat) (order : i < j) (bound : j < 3) :
      n.base.action (j + 1) ≠ n.base.action (i + 1) := by
    intro equal
    change n.base.singleton ++ actionSuffix ++
      String.ofList (Ali.spelling u (s.info.routineAt (j + 1)).specName) =
      n.base.singleton ++ actionSuffix ++
      String.ofList (Ali.spelling u (s.info.routineAt (i + 1)).specName) at equal
    have same := congrArg String.toList ((String.append_right_inj _).mp equal)
    exact actions i j order bound (by simpa only [String.toList_ofList] using same)
  intro x y equal
  have same := congrArg (identify n) equal
  rw [identify_name, identify_name] at same
  exact within_group n objectsApart (apart 0 1 (by decide) (by decide))
    (apart 0 2 (by decide) (by decide)) (apart 1 2 (by decide) (by decide)) x y same equal

end Report.Graph

namespace Admission.Inventory
open Report.Graph
variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources) (host : Host)

/-- All seven package owners are distinguishable from the admitted
source alone, in either order of the two task declarations. -/
theorem printed_distinct : Different (printedNames (a.job host) a.reportSource) := by
  apply owners
  · have keys := object_keys (u := a.job host) (s := a.reportSource) "" false
      rfl a.graph_workers a.graph_apart a.disjoint
    simp only [environment, Ali.Native.spelling_eq] at keys
    exact keys
  · intro i j order bound
    exact StaticTasks.Graph.Periodic.declaration_differs
      (Packed.left (a.routine_span (j + 1) (by omega) (by omega)).matched)
      (Packed.left (a.routine_span (i + 1) (by omega) (by omega)).matched)
      (a.action_names order bound)

end Admission.Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers
