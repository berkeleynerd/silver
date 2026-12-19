module

public import Silver.ScalarWorkerPolicyAliLayout
public import Silver.ScalarWorkerPolicyWorker
public import Silver.ScalarWorkerPipeline
public import Silver.StaticTaskWidths

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open PackageBindings ApplicationUnits ApplicationPackageNames
open ScalarFunctions.Initializers.MainPhysical.Application CurrentTools.Protected
open CurrentTools.Protected.Driver (Job Host)

set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

namespace Report.Graph
open StaticTasks (BoundWorker)
open StaticTasks.Graph (forJob library_spelling worker_width action_width object_spelling)

structure Widths (n : Names) : Prop where
  owner : ∀ e : Entity, ∀ main : Bool, (e.name n main).length ≤ Ali.maxWord
  declarations : ∀ id : Nat, 1 ≤ id → id ≤ 2 → (n.base.worker id).length ≤ Ali.maxWord
  singleton : n.base.singleton.length ≤ Ali.maxWord
  entry : n.base.entryName.length ≤ Ali.maxWord

private theorem helper_name {u : Job} {s : Source} (stem : String) (main : Bool)
    (capacity : Ali.Capacities u) (three : u.analysis.packageInfo.protectedRoutineCount = 3)
    (source : s.info = u.analysis.packageInfo) :
    (environment u s stem main).names.helperName.toList = Ali.externalName u (.caller (.routine 4)) := by
  let n := (environment u s stem main).names
  have spelling := bound_names u s stem main source
  change (n.base.libraryName ++ StaticTasks.Graph.separator ++
    String.ofList (Ali.Native.spellingCode.run u (s.info.routineAt 4).specName)).toList = _
  rw [String.toList_append, String.toList_append, String.toList_ofList,
    show n.base = _ from spelling, library_spelling capacity, Ali.Native.spelling_eq, source,
    Ali.externalName, three]
  rfl

/-- The task type and base name use the same declaration. The entry name
uses the shorter object separator. The helper is the first ordinary
package routine and is charged as such by the shared width proof. -/
theorem sized {u : Job} (s : Source) (stem : String) (main : Bool)
    (capacity : Ali.Capacities u) (three : u.analysis.packageInfo.protectedRoutineCount = 3)
    (four : u.analysis.packageInfo.routines.length = 4)
    (source : s.info = u.analysis.packageInfo)
    (workers : ∀ w ∈ [s.first,s.second], BoundWorker (text u.sources) u.analysis.packageInfo w) :
    Widths (environment u s stem main).names := by
  let n := (environment u s stem main).names
  have same : n.base = forJob u [s.first,s.second] := bound_names _ _ _ _ source
  have worker (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 2) :
      (n.base.worker i ++ StaticTasks.Graph.taskSuffix).length ≤ Ali.maxWord ∧
      (n.base.worker i).length ≤ Ali.maxWord := by
    rw [same]
    exact worker_width capacity workers (i := i) (by simp; omega)
  have action (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 3) :
      (n.base.action i).length ≤ Ali.maxWord := by
    rw [same]
    exact action_width capacity lo (by rw [three]; exact hi)
  refine ⟨?_, fun i lo hi => (worker i lo hi).2, ?_, ?_⟩
  · intro e m
    cases e with
    | root =>
      cases m
      · change n.base.libraryName.length ≤ _
        rw [same, ← String.length_toList, library_spelling capacity]
        exact Nat.le_trans capacity.unitWidth (Nat.le_add_right _ _)
      · exact (by decide : "main".length ≤ Ali.maxWord)
    | feed => exact action 1 (by decide) (by decide)
    | take => exact action 2 (by decide) (by decide)
    | publish => exact action 3 (by decide) (by decide)
    | function =>
      change n.helperName.length ≤ _
      rw [← String.length_toList, show n.helperName.toList = _ from helper_name stem main capacity three source]
      apply capacity.widths
      simp [Ali.symbols, Ali.packages, Ali.locals, Ali.ordinals, four]
    | first => exact (worker 1 (by decide) (by decide)).1
    | second => exact (worker 2 (by decide) (by decide)).1
  · change n.base.singleton.length ≤ _
    rw [same, ← String.length_toList, object_spelling capacity]
    exact capacity.singleton
  · have room := action 2 (by decide) (by decide)
    rw [same] at room
    let base := forJob u [s.first,s.second]
    change (base.singleton ++ StaticTasks.Graph.actionSuffix ++
      String.ofList (Ali.spelling u (u.analysis.packageInfo.routineAt 2).specName)).length ≤ _ at room
    change n.base.entryName.length ≤ _
    rw [same]
    change (base.singleton ++ StaticTasks.Graph.separator ++
      String.ofList (Ali.spelling u (u.analysis.packageInfo.routineAt 2).specName)).length ≤ _
    simp only [String.length_append, show StaticTasks.Graph.separator.length = 2 by rfl,
      show StaticTasks.Graph.actionSuffix.length = 3 by rfl] at room ⊢
    omega

private theorem separate {u : Job} {left right : NameSpan} (qualifier : String)
    (first : validName (text u.sources) left = true) (last : validName (text u.sources) right = true)
    (different : sameName (text u.sources) left right = false) :
    qualifier ++ String.ofList (Ali.spelling u left) ≠ qualifier ++ String.ofList (Ali.spelling u right) := by
  intro collision
  have equal := congrArg String.toList collision
  simp only [String.toList_append, String.toList_ofList] at equal
  exact StaticTasks.Graph.Periodic.declaration_differs first last different
    (List.append_cancel_left equal)

theorem object_keys {u : Job} {s : Source} (stem : String) (main : Bool)
    (source : s.info = u.analysis.packageInfo)
    (workers : ∀ w ∈ [s.first,s.second], BoundWorker (text u.sources) u.analysis.packageInfo w)
    (apart : ∀ w ∈ [s.first,s.second],
      sameName (text u.sources) w.declaration u.analysis.packageInfo.protectedObject = false)
    (different : sameName (text u.sources) s.first.declaration s.second.declaration = false) :
    (objects (environment u s stem main).names).Nodup := by
  let base := forJob u [s.first,s.second]
  let qualifier := base.libraryName ++ StaticTasks.Graph.separator
  have first := workers s.first (.head _)
  have second := workers s.second (by simp)
  have obj := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first.owner).1).2
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first.opened).1).2
  have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp second.opened).1).2
  have one : base.singleton ≠ base.worker 1 := (separate qualifier a obj (apart _ (.head _))).symm
  have two : base.singleton ≠ base.worker 2 := (separate qualifier b obj (apart _ (by simp))).symm
  have both : base.worker 1 ≠ base.worker 2 := separate qualifier a b different
  rw [objects, bound_names u s stem main source]
  change [base.singleton, base.worker 1, base.worker 2].Nodup
  simp [one, two, both]

end Report.Graph

namespace Admission.Inventory
open StaticTasks
variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources)

theorem graph_workers :
    ∀ w ∈ [a.reportSource.first,a.reportSource.second],
      BoundWorker (metadataText (sources.pool.take sources.used)) a.original.finalInfo w := by
  intro w member
  rw [← a.report_pair] at member
  have checked := a.valid_workers w member
  obtain ⟨original, active, rfl⟩ := List.mem_map.mp member
  have names := a.packed_bound original active
  have body := a.body_origin original active
  refine ⟨checked.declaration, checked.completion, checked.closing, ?_, ?_, names.opened,
    names.closed, names.owner, checked.positive, checked.bounded, names.operation⟩
  · rw [a.layout]
    exact (body original.objectName (by simp [ScalarReader.Worker.names])).1
  · rw [a.layout]
    exact (body original.operationName (by simp [ScalarReader.Worker.names])).1

theorem graph_apart :
    ∀ w ∈ [a.reportSource.first,a.reportSource.second],
      sameName (metadataText (sources.pool.take sources.used))
        w.declaration a.original.finalInfo.protectedObject = false := by
  intro w member
  have declared : w.declaration ∈ a.original.toStart.names := by
    rw [a.declared]
    rw [List.mem_cons, List.mem_singleton] at member
    rcases member with rfl | rfl <;> simp
  have allowed := a.packed_shape.names _ declared
  simp only [Reader.allowed, Bool.and_eq_true, Bool.not_eq_true'] at allowed
  rw [a.same_object]
  exact allowed.1.2

end Admission.Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers
