module

public import Silver.StaticTaskAli
public import Silver.PeriodicAliGroups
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
  have target (nonempty : 0 < workers.length) : 0 < unit.analysis.packageInfo.protectedRoutineCount := by
    have first := bound _ (List.getElem_mem nonempty)
    exact Nat.le_trans first.positive first.bound
  refine ⟨size, target, entry_capacity capacity bound size, ?_⟩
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

namespace Periodic
open Ali (Bytes Line)

/-- An underscore inside a component of an expanded name cannot be
immediately followed by another. The separator itself has two. -/
private def SingleUnderscores (word : Source) : Prop :=
  ∀ i : Nat, word[i]? = some 95 → word[i + 1]? ≠ some 95

private theorem spelling_components {u : Job} {name : NameSpan}
    (valid : validName (text u.sources) name = true) :
    (Ali.spelling u name).map Char.toNat =
      Named.canonicalName (text u.sources).bytes name.first name.after ∧
    SingleUnderscores ((Ali.spelling u name).map Char.toNat) := by
  let raw := ((text u.sources).slice name.first (name.after - 1)).bytes
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).2).2
  have letters (i : Nat) (inside : i < raw.length) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked i (List.mem_range.mpr inside))
  have codes : (Ali.spelling u name).map Char.toNat = raw.map lowercase := by
    rw [Ali.spelling, ite_eq_left valid, List.map_map]
    apply List.map_congr_left
    intro c member
    obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp member
    have letter : identifierCharacter (raw.getD i 0) = true := (letters i inside).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some, eq] at letter
    have code : (lowercase c).isValidChar := by
      apply Or.inl
      simp only [identifierCharacter, decide_eq_true_eq] at letter
      unfold lowercase
      split <;> omega
    change (Char.ofNat (lowercase c)).toNat = lowercase c
    rw [Char.ofNat, dite_eq_left code]
    rfl
  rw [codes]
  constructor
  · have bounds := (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).2.2.2
    have first : ((name.first : Int) - (text u.sources).first).toNat = name.first - 1 := by
      change ((name.first : Int) - 1).toNat = name.first - 1
      omega
    have after : name.after - 1 + 1 = name.after := by omega
    simp only [raw, ApplicationUnits.Native.SourceValue.slice, first, after, Named.canonicalName,
      Named.span, Cursor.remaining]
  · have underscore (i : Nat) (h : (raw.map lowercase)[i]? = some 95) : raw[i]? = some 95 := by
      rw [List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨c, byte, eq⟩ := h
      have equal : c = 95 := by unfold lowercase at eq; split at eq <;> omega
      exact equal ▸ byte
    intro i first second
    have a := underscore i first
    have b := underscore (i + 1) second
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp b
    have prior := (letters _ inside).2
    change (if raw.getD (i + 1) 0 = 95 then
      decide (0 < i + 1) && decide (raw.getD (i + 1 - 1) 0 ≠ 95) else true) = true at prior
    simp [List.getD_eq_getElem?_getD, a, b] at prior

/-- A package-qualified source name has a single separator. The runtime
state has two disjoint pairs of underscores that cannot share it. -/
private theorem no_clock {left right : Source}
    (libraryName : SingleUnderscores left) (localName : SingleUnderscores right) :
    left ++ [95, 95] ++ right ≠ "ada___ada__real_time__clock_time".toList.map Char.toNat := by
  intro eq
  by_cases enough : 5 ≤ left.length
  · have atLeft (i : Nat) (bound : i < left.length) :
        left[i]? = ("ada___ada__real_time__clock_time".toList.map Char.toNat)[i]? := by
      rw [← eq, List.append_assoc, List.getElem?_append_left bound]
    exact libraryName 3 (atLeft 3 (by omega)) (atLeft 4 (by omega))
  · let length := (left ++ [95,95]).length
    have small : length ≤ 9 := by simp [length]; omega
    have atRight (i : Nat) (bound : length ≤ i) :
        right[i - length]? = ("ada___ada__real_time__clock_time".toList.map Char.toNat)[i]? := by
      rw [← eq, List.getElem?_append_right bound]
    have first : right[9 - length]? = some 95 := atRight 9 small
    have second : right[10 - length]? = some 95 := atRight 10 (by omega)
    rw [show 10 - length = 9 - length + 1 by omega] at second
    exact localName _ first second

private theorem expanded_no_clock {u : Job} {a b : NameSpan} (e : Env)
    (left : validName (text u.sources) a = true) (right : validName (text u.sources) b = true) :
    (String.ofList (Ali.spelling u a) ++ separator ++ String.ofList (Ali.spelling u b)).toList ≠
      clockState.bytes e := by
  intro same
  have raw := congrArg (List.map Char.toNat) same
  simp only [String.toList_append, String.toList_ofList, List.map_append] at raw
  exact no_clock (spelling_components left).2 (spelling_components right).2 raw

private theorem declaration_differs {u : Job} {a b : NameSpan}
    (left : validName (text u.sources) a = true) (right : validName (text u.sources) b = true)
    (different : sameName (text u.sources) a b = false) :
    Ali.spelling u a ≠ Ali.spelling u b := by
  intro same
  obtain ⟨p, l, m⟩ := (of_decide_eq_true (Bool.and_eq_true_iff.mp left).1).2.2.2
  obtain ⟨q, r, n⟩ := (of_decide_eq_true (Bool.and_eq_true_iff.mp right).1).2.2.2
  have actual : sameName (text u.sources) a b = true := by
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨left, right⟩,
      (Named.equalName_iff _ _ _ _ _ p (Nat.le_of_lt l) m q (Nat.le_of_lt r) n).mpr ?_⟩
    rw [← (spelling_components left).1, ← (spelling_components right).1, same]
  rw [different] at actual
  contradiction

theorem mailbox_objects {u : Job} {ws : List Reader.Worker}
    (timed : enabled.run ws = true) (entry : Entries.declared u = true)
    (capacity : Ali.Capacities u) (sizes : Widths u ws) (unique : Identified u ws false)
    (bound : ∀ w ∈ ws, BoundWorker (text u.sources) u.analysis.packageInfo w)
    (different : ∀ w ∈ ws,
      sameName (text u.sources) w.declaration u.analysis.packageInfo.protectedObject = false) :
    (mailboxObjects.map (Value.bytes (context u ws false))).Nodup := by
  let e := context u ws false
  have library := completeMetadata_valid capacity.complete
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at library
  have name := library.2.1
  have two := (of_decide_eq_true entry).1
  have size := sizes.both
  have p : e.producer - 1 < ws.length := by
    have active := producer_index timed
    change producer.run ws - 1 < ws.length
    omega
  have c : e.consumer - 1 < ws.length := by
    unfold Env.consumer other
    split <;> omega
  have obj := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (bound _ (List.getElem_mem p)).owner).1).2
  have objectClock : e.ns.singleton.toList ≠ clockState.bytes e := expanded_no_clock e name obj
  have separate (i : Nat) (inside : i - 1 < ws.length) :
      e.ns.singleton.toList ≠ (e.ns.worker i).toList ∧ (e.ns.worker i).toList ≠ clockState.bytes e := by
    have w := bound _ (List.getElem_mem inside)
    have decl := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp w.opened).1).2
    have field : WorkerName.declaration.atIndex ws i = ws[i-1].declaration := by
      rw [WorkerName.atIndex, List.getElem?_eq_getElem inside]
      rfl
    have worker : e.ns.worker i = e.ns.libraryName ++ separator ++
        String.ofList (Ali.spelling u ws[i-1].declaration) := by rw [← field]; rfl
    rw [worker]
    refine ⟨?_, expanded_no_clock e name decl⟩
    intro eq
    change (e.ns.libraryName ++ separator ++
      String.ofList (Ali.spelling u u.analysis.packageInfo.protectedObject)).toList = _ at eq
    simp only [String.toList_append, String.toList_ofList] at eq
    exact declaration_differs decl obj (different _ (List.getElem_mem inside))
      (List.append_cancel_left eq.symm)
  obtain ⟨objectWorker, workerClock⟩ := separate _ p
  obtain ⟨objectPeer, peerClock⟩ := separate _ c
  have tasks : (e.ns.worker e.producer).toList ≠ (e.ns.worker e.consumer).toList := by
    intro same
    have distinct := ((distinct_timing sizes unique rfl).2 entry).2.2.2.2.2
    apply distinct
    change (e.ns.worker e.producer ++ taskSuffix).toList = (e.ns.worker e.consumer ++ taskSuffix).toList
    rw [String.toList_append, String.toList_append, same]
  change (e.ns.singleton.toList :: (e.ns.worker e.producer).toList ::
    (e.ns.worker e.consumer).toList :: clockState.bytes e :: []).Nodup
  simp [objectWorker, objectPeer, objectClock, tasks, workerClock, peerClock]

/-- Distinctness follows from the accepted names. Applying it to the
four membership tests gives the exact multiset on the physical row. -/
theorem mailbox_synchronization {u : Job} {ws : List Reader.Worker} {rows : List Line}
    (evidence : Census (context u ws false) rows) (timed : enabled.run ws = true)
    (entry : Entries.declared u = true) (capacity : Ali.Capacities u)
    (sizes : Widths u ws) (unique : Identified u ws false)
    (bound : ∀ w ∈ ws, BoundWorker (text u.sources) u.analysis.packageInfo w)
    (different : ∀ w ∈ ws,
      sameName (text u.sources) w.declaration u.analysis.packageInfo.protectedObject = false) :
    ∃ row ∈ rows, Shape (context u ws false) .mailboxSync row ∧
      (row.drop 3).Perm (mailboxObjects.map (Value.bytes (context u ws false))) :=
  mailbox_permutation evidence timed entry (mailbox_objects timed entry capacity sizes unique bound different)

end Periodic

end Silver.Packages.ProtectedObjects.StaticTasks.Graph
