module

public import Silver.StaticTaskAli
public import Silver.StaticTaskBoundWorker
public import Silver.ProtectedAliWidths

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph
open PackageBindings ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Driver (Job)

variable {unit : Job} {workers : List Reader.Worker}

private theorem spelling_valid {name : NameSpan}
    (valid : validName (text unit.sources) name = true) :
    Ali.spelling unit name =
      (Named.canonicalName (text unit.sources).bytes name.first name.after).map Char.ofNat := by
  have bounds := (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).2.2.2
  have first : ((name.first : Int) - (text unit.sources).first).toNat = name.first - 1 := by
    change ((name.first : Int) - 1).toNat = name.first - 1
    omega
  have after : name.after - 1 + 1 = name.after := by omega
  simp only [Ali.spelling, valid, ↓reduceIte, ApplicationUnits.Native.SourceValue.slice,
    first, after, Named.canonicalName, Named.span, Cursor.remaining, List.map_map]
  rfl

private theorem same_spelling {a b : NameSpan}
    (same : sameName (text unit.sources) a b = true) :
    Ali.spelling unit a = Ali.spelling unit b := by
  simp only [sameName, Bool.and_eq_true] at same
  obtain ⟨⟨left, right⟩, names⟩ := same
  obtain ⟨p, l, m⟩ := (of_decide_eq_true (Bool.and_eq_true_iff.mp left).1).2.2.2
  obtain ⟨q, r, n⟩ := (of_decide_eq_true (Bool.and_eq_true_iff.mp right).1).2.2.2
  rw [spelling_valid left, spelling_valid right,
    (Named.equalName_iff _ _ _ _ _ p (Nat.le_of_lt l) m q (Nat.le_of_lt r) n).mp names]

/-- The name supplied to Header_Row and the prefix of every expanded
graph owner use the same original package identifier as the project. -/
theorem library_spelling (capacity : Ali.Capacities unit) :
    (forJob unit workers).libraryName.toList = Ali.unitName unit := by
  have valid := completeMetadata_valid capacity.complete
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  change (String.ofList (Ali.spelling unit
    ⟨unit.analysis.packageInfo.nameFirst, unit.analysis.packageInfo.nameAfter⟩)).toList = _
  rw [String.toList_ofList, Ali.spelling, ite_eq_left valid.2.1, Ali.unitName,
    Driver.packageName, String.toList_ofList]

private theorem object_spelling (capacity : Ali.Capacities unit) :
    (forJob unit workers).singleton.toList = Ali.objectName unit := by
  change ((forJob unit workers).libraryName ++ separator ++
    String.ofList (Ali.spelling unit unit.analysis.packageInfo.protectedObject)).toList = _
  rw [String.toList_append, String.toList_append, library_spelling capacity, String.toList_ofList]
  rfl

/-- The worker call spells the selected action at its occurrence in the
body. Bound_Worker links this occurrence to the declaration in the spec. -/
theorem operation_eq_action
    (bound : ∀ w ∈ workers, BoundWorker (text unit.sources) unit.analysis.packageInfo w)
    {i : Nat} (inside : i - 1 < workers.length) :
    (forJob unit workers).operation i =
      (forJob unit workers).action workers[i-1].target := by
  have selected := bound _ (List.getElem_mem inside)
  have field : WorkerName.operation.atIndex workers i = workers[i-1].operationName := by
    rw [WorkerName.atIndex, List.getElem?_eq_getElem inside]
    rfl
  change (forJob unit workers).singleton ++ actionSuffix ++
    String.ofList (Ali.spelling unit (WorkerName.operation.atIndex workers i)) = _
  rw [field, same_spelling selected.operation]
  rfl

private theorem action_width (capacity : Ali.Capacities unit)
    {i : Nat} (positive : 0 < i) (enabled : i ≤ unit.analysis.packageInfo.protectedRoutineCount) :
    ((forJob unit workers).action i).length ≤ Ali.maxWord := by
  have member : Ali.Symbol.caller (.routine i) ∈ Ali.symbols unit := by
    simp [Ali.symbols, Ali.packages, Ali.locals, Ali.ordinals]
    have valid := completeMetadata_valid capacity.complete
    simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
    have header := valid.2.2.2.1
    simp only [protectedHeaderValid, Bool.and_eq_true, and_assoc] at header
    have count := (of_decide_eq_true header.2.2.2.2.1).2
    exact ⟨i - 1, by omega, by omega⟩
  have width := capacity.widths _ member
  rw [Ali.externalName, ite_eq_left enabled] at width
  change ((forJob unit workers).singleton ++ actionSuffix ++
    String.ofList (Ali.spelling unit (unit.analysis.packageInfo.routineAt i).specName)).length ≤ _
  rw [← String.length_toList, String.toList_append, String.toList_append, object_spelling capacity,
    String.toList_ofList]
  exact width

/-- Charge the package identifier to its equal-length copy in the body.
The worker declaration ends in the preceding specification. Both lengths
are thus paid out of disjoint slices of the single source budget. -/
private theorem worker_room (capacity : Ali.Capacities unit) {w}
    (bound : BoundWorker (text unit.sources) unit.analysis.packageInfo w) :
    (Ali.unitName unit).length + (Ali.spelling unit w.declaration).length ≤ maxSourceLength := by
  have complete := capacity.complete
  simp only [completeMetadata, Bool.and_eq_true] at complete
  have present := Nat.ne_of_gt (of_decide_eq_true complete.1.1.2)
  have valid := complete.1.1.1
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  have pool := of_decide_eq_true valid.1
  have body := valid.2.2.2.2.1
  simp only [present, ↓reduceIte, inUnit, sameName, Named.equalName, Bool.and_eq_true,
    decide_eq_true_eq] at body
  simp only [Metadata.unitLayout] at pool
  have span := of_decide_eq_true bound.declaration
  have declared := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp bound.opened).1).2
  simp only [Ali.unitName, Driver.packageName, String.toList_ofList, List.length_map,
    Ali.spelling, declared, ↓reduceIte, ApplicationUnits.Native.SourceValue.slice, List.length_take]
  omega

private theorem worker_width (capacity : Ali.Capacities unit)
    (bound : ∀ w ∈ workers, BoundWorker (text unit.sources) unit.analysis.packageInfo w)
    {i : Nat} (inside : i - 1 < workers.length) :
    ((forJob unit workers).worker i ++ taskSuffix).length ≤ Ali.maxWord ∧
    ((forJob unit workers).worker i).length ≤ Ali.maxWord := by
  have room := worker_room capacity (bound _ (List.getElem_mem inside))
  have field : WorkerName.declaration.atIndex workers i = workers[i-1].declaration := by
    rw [WorkerName.atIndex, List.getElem?_eq_getElem inside]
    rfl
  have worker : (forJob unit workers).worker i = (forJob unit workers).libraryName ++ separator ++
      String.ofList (Ali.spelling unit workers[i-1].declaration) := by
    rw [← field]
    rfl
  rw [worker, ← String.length_toList, ← String.length_toList]
  simp only [String.toList_append, String.toList_ofList, library_spelling capacity,
    List.length_append, show separator.toList.length = 2 by rfl,
    show taskSuffix.toList.length = 2 by rfl, Ali.maxWord]
  omega

private theorem four {kind owner arg : String}
    (tag : kind.length ≤ Ali.maxWord) (name : owner.length ≤ Ali.maxWord)
    (last : arg.length ≤ Ali.maxWord) : fits [graphTag, kind, owner, arg] = true := by
  simp [fits, show graphTag.length ≤ Ali.maxWord by decide, tag, name, last]

private theorem five {kind owner arg last : String}
    (tag : kind.length ≤ Ali.maxWord) (name : owner.length ≤ Ali.maxWord)
    (fourth : arg.length ≤ Ali.maxWord) (fifth : last.length ≤ Ali.maxWord) :
    fits [graphTag, kind, owner, arg, last] = true := by
  simp [fits, show graphTag.length ≤ Ali.maxWord by decide, tag, name, fourth, fifth]

private theorem entry_width (capacity : Ali.Capacities unit)
    (present : unit.analysis.packageInfo.protectedRoutineCount = 2) :
    (forJob unit workers).entryName.toList.length ≤ Ali.maxWord := by
  have action := action_width (workers := workers) capacity (i := 2) (by decide) (Nat.le_of_eq present.symm)
  change ((forJob unit workers).singleton ++ actionSuffix ++
    String.ofList (Ali.spelling unit (unit.analysis.packageInfo.routineAt 2).specName)).length ≤ _ at action
  change ((forJob unit workers).singleton ++ separator ++
    String.ofList (Ali.spelling unit (unit.analysis.packageInfo.routineAt 2).specName)).toList.length ≤ _
  simp only [String.length_toList, String.length_append,
    show separator.length = 2 by rfl, show actionSuffix.length = 3 by rfl] at action ⊢
  omega

open Entries in
private theorem entry_capacity (capacity : Ali.Capacities unit)
    (bound : ∀ w ∈ workers, BoundWorker (text unit.sources) unit.analysis.packageInfo w)
    (size : unit.analysis.packageInfo.protectedRoutineCount ≤ workers.length) (m : Bool) :
    Entries.Capacity (context unit workers m) := by
  intro k wanted
  have has : declared unit = true := (Bool.and_eq_true_iff.mp wanted).1
  have present := (of_decide_eq_true has).1
  have name := entry_width (workers := workers) capacity present
  have action (i) (lo : 0 < i) (hi : i ≤ 2) :
      ((forJob unit workers).action i).toList.length ≤ Ali.maxWord := by
    rw [String.length_toList]
    exact action_width capacity lo (by omega)
  have workerFits (i) (hi : i ≤ 2) : Fits (Entries.worker (context unit workers m) i) := by
    refine ⟨?_, by decide, ?_⟩
    · simp only [context, String.length_toList]
      exact (worker_width capacity bound (i := i) (by omega)).1
    · unfold room
      split <;> simp [context, name]
  cases k with
  | queue => exact name
  | root =>
    cases m
    · refine ⟨?_, (by decide : packageKind.length ≤ Ali.maxWord), by simp [room]⟩
      change (forJob unit workers).libraryName.toList.length ≤ _
      rw [library_spelling capacity]
      exact Nat.le_trans capacity.unitWidth (Nat.le_add_right _ _)
    · exact ⟨(by decide : Ali.mainName.length ≤ Ali.maxWord),
        (by decide : procedureKind.length ≤ Ali.maxWord), by simp [room]⟩
  | procedure => exact ⟨action 1 (by decide) (by decide), by decide, by simp [room]⟩
  | entry => exact ⟨action 2 (by decide) (by decide), by decide, by simp [room]⟩
  | first => exact workerFits 1 (by decide)
  | second => exact workerFits 2 (by decide)

theorem widths (capacity : Ali.Capacities unit)
    (bound : ∀ w ∈ workers, BoundWorker (text unit.sources) unit.analysis.packageInfo w)
    (size : unit.analysis.packageInfo.protectedRoutineCount ≤ workers.length) :
    Widths unit workers := by
  refine ⟨size, entry_capacity capacity bound size, ?_⟩
  have root : (forJob unit workers).libraryName.length ≤ Ali.maxWord := by
    rw [← String.length_toList, library_spelling capacity]
    exact Nat.le_trans capacity.unitWidth (Nat.le_add_right _ _)
  have obj : (forJob unit workers).singleton.length ≤ Ali.maxWord := by
    rw [← String.length_toList, object_spelling capacity]
    exact capacity.singleton
  have mainName : "main".length ≤ Ali.maxWord := by decide
  have one : "1".length ≤ Ali.maxWord := by decide
  intro main key enabled
  cases key with
  | root =>
    cases main with
    | true => exact four (by decide) mainName (by decide)
    | false => exact four (by decide) root (by decide)
  | singleton => exact four (by decide) obj (by decide)
  | action i =>
    have range := of_decide_eq_true (Bool.and_eq_true_iff.mp enabled).2
    exact four (by decide) (action_width capacity range.1 range.2) (by decide)
  | worker kind i =>
    have range := of_decide_eq_true (Bool.and_eq_true_iff.mp enabled).2
    have inside : i - 1 < workers.length := by omega
    have selected := bound _ (List.getElem_mem inside)
    have target : ((forJob unit workers).operation i).length ≤ Ali.maxWord := by
      rw [operation_eq_action bound inside]
      exact action_width capacity selected.positive selected.bound
    obtain ⟨owner, name⟩ := worker_width capacity bound inside
    cases kind with
    | instanceRow => exact five (by decide) owner name one
    | direct => exact five (by decide) owner one target
    | locking => exact five (by decide) owner obj target

end Silver.Packages.ProtectedObjects.StaticTasks.Graph
