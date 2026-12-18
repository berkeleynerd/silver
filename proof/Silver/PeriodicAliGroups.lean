module

public import Silver.PeriodicAliScan

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph.Periodic
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line)
open Driver (Job)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private theorem exact_group {expected actual : Line} (fresh : expected.Nodup)
    (all : expected ⊆ actual) (width : actual.length ≤ expected.length) :
    actual.Perm expected := by
  apply List.Perm.symm
  induction expected generalizing actual with
  | nil =>
    have empty : actual = [] := List.eq_nil_of_length_eq_zero (by simpa using width)
    subst actual
    exact .nil
  | cons x xs ih =>
    have present : x ∈ actual := all (.head _)
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp fresh
    refine List.cons_perm_iff_perm_erase.mpr ⟨present, ih tail ?_ ?_⟩
    · intro y mem
      have other : y ≠ x := fun eq => absent (eq ▸ mem)
      exact (List.mem_erase_of_ne other).mpr (all (.tail _ mem))
    · rw [List.length_erase_of_mem present]
      rw [List.length_cons] at width
      omega

/-- Membership tests on a bounded contiguous group suffice to determine
its entire physical contents, including multiplicities, for distinct names. -/
theorem group {e : Env} {k : Item} {row : Line} {start : Nat} {values : List Value}
    (shape : Shape e k row)
    (columns : ∀ v ∈ values, Column.mk start values.length v ∈ k.columns)
    (fresh : (values.map (Value.bytes e)).Nodup) :
    ((row.drop start).take values.length).Perm (values.map (Value.bytes e)) := by
  refine exact_group fresh ?_ ?_
  · intro word mem
    obtain ⟨v, inside, rfl⟩ := List.mem_map.mp mem
    exact shape.2.2.2 _ (columns v inside)
  · rw [List.length_take, List.length_map]
    exact Nat.min_le_left _ _

private def runtimeNames : Line :=
  ["ada___ada__real_time__clock".toList, "ada___ada__real_time__Oadd".toList,
   "ada___ada__real_time__Osubtract".toList, "ada___ada__real_time__milliseconds".toList,
   "ada___ada__real_time__seconds".toList]

/-- GNAT's anonymous protected type contributes a capital T, absent from
all five runtime names, regardless of the source-chosen identifiers. -/
theorem different_calls (u : Job) (ws : List Reader.Worker) :
    (callees.map (Value.bytes (context u ws false))).Nodup := by
  change (((forJob u ws).action 1).toList :: runtimeNames).Nodup
  refine List.nodup_cons.mpr ⟨?_, by decide⟩
  intro same
  have absent : runtimeNames.all (fun word => decide ('T' ∉ word)) = true := by decide
  have no := of_decide_eq_true (List.all_eq_true.mp absent _ same)
  apply no
  change 'T' ∈ ((forJob u ws).singleton ++ actionSuffix ++
    String.ofList (Ali.spelling u (u.analysis.packageInfo.routineAt 1).specName)).toList
  rw [String.toList_append, String.toList_append]
  exact List.mem_append_left _ (List.mem_append_right _ (by decide : 'T' ∈ actionSuffix.toList))

/-- Even a matching edit to both phases must leave precisely the
protected procedure and the five runtime operations in the worker set. -/
theorem direct_calls {u : Job} {ws : List Reader.Worker} {rows : List Line}
    (evidence : Census (context u ws false) rows) (timed : enabled.run ws = true) :
    ∃ row ∈ rows, Shape (context u ws false) .calls row ∧
      (row.drop 4).Perm (callees.map (Value.bytes (context u ws false))) := by
  obtain ⟨row, mem, _, shape⟩ := present (k := .calls) evidence timed rfl
  refine ⟨row, mem, shape, ?_⟩
  have fields : ∀ v ∈ callees, Column.mk 4 callees.length v ∈ Item.calls.columns := by
    intro v inside
    change Column.mk 4 callees.length v ∈
      (Column.mk 3 1 (.literal "6") :: (callees.map fun w => Column.mk 4 callees.length w) ++ [])
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨v, inside, rfl⟩))
  have width : (row.drop 4).length ≤ callees.length := by
    rw [List.length_drop, shape.1]
    decide
  simpa only [List.take_of_length_le width] using group shape fields (different_calls u ws)

/-- Successful matching covers all the extra rows of the integrated
mailbox on the original stream, independent of worker declaration order. -/
theorem mailbox_rows {u : Job} {ws : List Reader.Worker} {rows : List Line}
    (evidence : Census (context u ws false) rows) (timed : enabled.run ws = true)
    (entry : Entries.declared u = true) :
    ∀ k ∈ mailboxSlots, ∃ row ∈ rows, Shape (context u ws false) k row := by
  intro k mem
  have extra : k ≠ .synchronized := by
    intro eq
    subst k
    exact (by decide : Item.synchronized ∉ mailboxSlots) mem
  have requiredHere : required.run (context u ws false) k = true := by
    simp [required, context, extra, entry, mem]
  obtain ⟨row, inside, _, shape⟩ := present evidence timed requiredHere
  exact ⟨row, inside, shape⟩

/-- All four names are tested across the entire synchronization set.
Under the distinct source and runtime names, no duplicate or replacement
can occupy a position, regardless of the producer's iteration order. -/
theorem mailbox_permutation {u : Job} {ws : List Reader.Worker} {rows : List Line}
    (evidence : Census (context u ws false) rows) (timed : enabled.run ws = true)
    (entry : Entries.declared u = true)
    (distinct : (mailboxObjects.map (Value.bytes (context u ws false))).Nodup) :
    ∃ row ∈ rows, Shape (context u ws false) .mailboxSync row ∧
      (row.drop 3).Perm (mailboxObjects.map (Value.bytes (context u ws false))) := by
  obtain ⟨row, inside, shape⟩ := mailbox_rows evidence timed entry .mailboxSync (by decide)
  refine ⟨row, inside, shape, ?_⟩
  have fields : ∀ v ∈ mailboxObjects, Column.mk 3 mailboxObjects.length v ∈ Item.mailboxSync.columns := by
    intro v member
    change Column.mk 3 mailboxObjects.length v ∈
      ((mailboxObjects.map fun w => Column.mk 3 mailboxObjects.length w) ++ [])
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, member, rfl⟩)
  have width : (row.drop 3).length ≤ mailboxObjects.length := by
    rw [List.length_drop, shape.1]
    decide
  simpa only [List.take_of_length_le width] using group shape fields distinct

theorem Layout.unique {e : Env} {s t : Seen} {rows : List Line}
    (physical : Layout e s rows t) (initial : s.Nodup) : t.Nodup := by
  induction physical with
  | done => exact initial
  | skip _ _ ih => exact ih initial
  | keep _ _ _ fresh _ _ ih => exact ih (List.nodup_cons.mpr ⟨fresh, initial⟩)

theorem exactly_once {e : Env} {rows : List Line} (evidence : Census e rows)
    (timed : e.timed = true) :
    ∃ seen, Layout e [] rows seen ∧
      ∀ k, seen.count k = if required.run e k then 1 else 0 := by
  obtain ⟨seen, layout, all⟩ := evidence
  refine ⟨seen, layout, ?_⟩
  intro k
  simp only [(layout.unique (by simp)).count, all timed]

/-- Ordinary workers and the existing entry route preserve every raw
row and require no periodic records, even when other analyses are present. -/
theorem untimed {e : Env} (off : e.timed = false) (rows : List Line) :
    Census e rows ∧ audit e rows = true ∧ rows.map (project e) = rows := by
  have unchanged (row : Line) : relevant e row = false ∧ selected e row = false ∧
      project e row = row := by
    match row with
    | [] | [_] => exact ⟨rfl, rfl, rfl⟩
    | _ :: _ :: _ => simp [relevant, selected, project, isCall, off]
  have same : Layout e [] rows [] ∧ rows.foldlM (advance e) [] = some [] ∧
      rows.map (project e) = rows := by
    induction rows with
    | nil => exact ⟨.done _, rfl, rfl⟩
    | cons row rest ih =>
      obtain ⟨unused, skipped, stable⟩ := unchanged row
      refine ⟨.skip unused ih.1, ?_, ?_⟩
      · rw [List.foldlM_cons, advance, skipped]
        exact ih.2.1
      · rw [List.map_cons, stable, ih.2.2]
  refine ⟨⟨[], same.1, by simp [off]⟩, ?_, same.2.2⟩
  simp [audit, same.2.1, covered, off]

end Silver.Packages.ProtectedObjects.StaticTasks.Graph.Periodic
