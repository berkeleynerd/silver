module

public import Silver.PeriodicAli

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph.Periodic
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line)
open Driver (Job)

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def taskOwner (e : Env) := Value.task.bytes e
def peerOwner (e : Env) := Value.peerTask.bytes e

/-- An altered task-kind token cannot hide a second record for the same
worker. A changed owner cannot hide another record of task kind either. -/
def relevant (e : Env) (row : Line) : Bool :=
  match row with
  | tag :: kind :: _ =>
    e.timed && tag == graphTag.toList &&
      (kind == Kind.instanceRow.tag.toList ||
       (kind == Kind.direct.tag.toList && decide (row.length ≠ 4)) ||
       kind == proofTag.toList || kind == Kind.locking.tag.toList ||
       (kind == Entries.globalsTag && (row[5]? == some Entries.taskKind ||
          (row[2]? == some (taskOwner e) || (e.has && row[2]? == some (peerOwner e))))) ||
       kind == remoteTag.toList || kind == initTag.toList || kind == volatileTag.toList ||
       kind == syncTag.toList)
  | _ => false

def selected (e : Env) (row : Line) : Bool :=
  match row with
  | tag :: kind :: _ =>
    e.timed && Entries.field tag graphTag.toList &&
      (Entries.field kind Kind.instanceRow.tag.toList ||
       (Entries.field kind Kind.direct.tag.toList && decide (min row.length 57 ≠ 4)) ||
       Entries.field kind proofTag.toList || Entries.field kind Kind.locking.tag.toList ||
       (Entries.field kind Entries.globalsTag && (atWord row 5 Entries.taskKind ||
          (atWord row 2 (taskOwner e) || (e.has && atWord row 2 (peerOwner e))))) ||
       Entries.field kind remoteTag.toList || Entries.field kind initTag.toList ||
       Entries.field kind volatileTag.toList || Entries.field kind syncTag.toList)
  | _ => false

def Capacity (e : Env) := e.timed = true → Room e

theorem selected_eq {e : Env} (cap : Capacity e) (row : Line) :
    selected e row = relevant e row := by
  match row with
  | [] | [_] => rfl
  | tag :: kind :: rest =>
    by_cases active : e.timed = true
    · have small : (taskOwner e).length ≤ Ali.maxWord := by
        simpa only [taskOwner, Value.bytes, String.length_toList] using (cap active).task
      have peer : ∀ r, (e.has = true ∧ atWord r 2 (peerOwner e) = true) ↔
          (e.has = true ∧ r[2]? = some (peerOwner e)) := by
        intro r
        apply and_congr_right
        intro has
        exact atWord_exact _ _ _ (by
          simpa only [peerOwner, Value.bytes, String.length_toList] using (cap active).peerTask has)
      have count : ∀ n, min n 57 ≠ 4 ↔ n ≠ 4 := by intro n; omega
      apply Bool.eq_iff_iff.mpr
      simp only [selected, relevant, Bool.and_eq_true, Bool.or_eq_true, Entries.field, beq_iff_eq,
        decide_eq_true_eq, count, peer, atWord_exact _ _ Entries.taskKind (by decide), atWord_exact _ _ _ small,
        Entries.literal_match (value := graphTag.toList) (by decide),
        Entries.literal_match (value := Kind.instanceRow.tag.toList) (by decide),
        Entries.literal_match (value := Kind.direct.tag.toList) (by decide),
        Entries.literal_match (value := proofTag.toList) (by decide),
        Entries.literal_match (value := Kind.locking.tag.toList) (by decide),
        Entries.literal_match (value := Entries.globalsTag) (by decide),
        Entries.literal_match (value := remoteTag.toList) (by decide),
        Entries.literal_match (value := initTag.toList) (by decide),
        Entries.literal_match (value := volatileTag.toList) (by decide),
        Entries.literal_match (value := syncTag.toList) (by decide)]
    · simp [selected, relevant, Bool.eq_false_iff.mpr active]

/-- These pairs are the only ambiguous tags and field counts. Distinguish
the four empty proof sets by their owners, and both instances and locks
by the same two task names as the common graph. -/
private def overlaps : List (Item × Item) :=
  [(.root, .action), (.root, .entryProof), (.root, .consumerProof),
   (.action, .entryProof), (.action, .consumerProof), (.entryProof, .consumerProof),
   (.instanceRow, .consumerInstance), (.lock, .consumerLock)]

private theorem same_slot (i j : Item) (tag : i.tag = j.tag) (arity : i.arity = j.arity) :
    i = j ∨ (i, j) ∈ overlaps ∨ (j, i) ∈ overlaps := by
  have casesChecked : slots.all (fun a => slots.all (fun b =>
      decide (a.tag = b.tag → a.arity = b.arity →
        a = b ∨ (a, b) ∈ overlaps ∨ (b, a) ∈ overlaps))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp casesChecked i (member i)) j (member j)) tag arity

def Distinct (e : Env) : Prop :=
  e.main = false →
    Value.root.bytes e ≠ Value.action.bytes e ∧
      (e.has = true →
        Value.root.bytes e ≠ Value.entryAction.bytes e ∧
        Value.root.bytes e ≠ Value.peerTask.bytes e ∧
        Value.action.bytes e ≠ Value.entryAction.bytes e ∧
        Value.action.bytes e ≠ Value.peerTask.bytes e ∧
        Value.entryAction.bytes e ≠ Value.peerTask.bytes e ∧
        Value.task.bytes e ≠ Value.peerTask.bytes e)

private theorem disjoint {e : Env} {i j : Item} (uniq : Distinct e)
    (pair : (i, j) ∈ overlaps) (need : required.run e j = true) :
    i.third.bytes e ≠ j.third.bytes e := by
  have notRoot : j ≠ .root := by
    intro eq
    subst j
    simp [overlaps] at pair
  have lib : e.main = false := by
    cases h : e.main
    · rfl
    · simp [required, h, notRoot] at need
  have names := uniq lib
  simp only [overlaps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at pair
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact names.1
  all_goals
    have has : e.has = true := by simpa [required, lib, mailboxSlots] using need
    obtain ⟨rootEntry, rootPeer, actions, actionPeer, entryPeer, tasks⟩ := names.2 has
    first | exact rootEntry | exact rootPeer | exact actions | exact actionPeer | exact entryPeer | exact tasks

theorem single {e : Env} {i j : Item} {row : Line} (uniq : Distinct e)
    (a : required.run e i = true) (b : required.run e j = true)
    (x : Shape e i row) (y : Shape e j row) : i = j := by
  have equal := Option.some.inj (x.2.1.symm.trans y.2.1)
  have same : i.tag = j.tag := by simpa using congrArg String.ofList equal
  have name := Option.some.inj (x.2.2.1.symm.trans y.2.2.1)
  rcases same_slot i j same (x.1.symm.trans y.1) with done | fwd | rev
  · exact done
  · exact False.elim (disjoint uniq fwd b name)
  · exact False.elim (disjoint uniq rev a name.symm)

abbrev Seen := List Item

def earlier (s : Seen) (k : Item) : Prop := ∀ j ∈ prior k, j ∈ s

def ordered (s : Seen) (k : Item) := (prior k).all fun j => decide (j ∈ s)

theorem ordered_eq (s : Seen) (k : Item) : ordered s k = true ↔ earlier s k := by
  unfold ordered earlier
  cases prior k <;> simp

def find (e : Env) (row : Line) : Option Item :=
  slots.find? fun k => required.run e k && test e k row

def advance (e : Env) (s : Seen) (row : Line) : Option Seen :=
  if selected e row then
    if e.aligned then do
      let k ← find e row
      if k ∉ s ∧ ordered s k then some (k :: s) else none
    else none
  else some s

def covered (e : Env) (s : Seen) : Bool :=
  !e.timed || slots.all (fun k => decide (k ∈ s) == required.run e k)

def audit (e : Env) (rows : List Line) : Bool :=
  match rows.foldlM (advance e) [] with
  | some s => covered e s
  | none => false

/-- The physical layout specifies the occurrences, operands and order
on the original word lists. It has no successful-parser hypothesis. -/
inductive Layout (e : Env) : Seen → List Line → Seen → Prop
  | done (s) : Layout e s [] s
  | skip {s t row rest} : relevant e row = false →
      Layout e s rest t → Layout e s (row :: rest) t
  | keep {s t k row rest} : relevant e row = true → required.run e k = true →
      Shape e k row → k ∉ s → earlier s k →
      Layout e (k :: s) rest t → Layout e s (row :: rest) t

def Census (e : Env) (rows : List Line) : Prop :=
  ∃ seen, Layout e [] rows seen ∧ (e.timed = true → ∀ k, k ∈ seen ↔ required.run e k = true)

variable {e : Env} {row : Line} {k : Item} {rows : List Line} {s t : Seen}

theorem active (used : relevant e row = true) : e.timed = true := by
  match row with
  | [] | [_] => contradiction
  | _ :: _ :: _ => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp used).1).1

theorem find_exact (room : Room e) (found : find e row = some k) :
    required.run e k = true ∧ Shape e k row := by
  unfold find at found
  have ok := List.find?_some found
  obtain ⟨needed, actual⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨needed, (test_exact room k row needed).mp actual⟩

theorem recognize (room : Room e) (uniq : Distinct e) (needed : required.run e k = true)
    (printed : Shape e k row) : find e row = some k := by
  cases found : find e row with
  | none =>
    have absent := List.find?_eq_none.mp found k (member k)
    have present := (test_exact room k row needed).mpr printed
    simp [needed, present] at absent
  | some j =>
    obtain ⟨used, matched⟩ := find_exact room found
    exact congrArg some (single uniq used needed matched printed)

theorem scan_sound (cap : Capacity e) (ok : rows.foldlM (advance e) s = some t) :
    Layout e s rows t := by
  induction rows generalizing s with
  | nil =>
    have eq : s = t := by simpa using ok
    subst s
    exact .done _
  | cons row rows ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨after, step, rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [advance, selected_eq cap] at step
    split at step
    · rename_i used
      split at step <;> try contradiction
      obtain ⟨k, found, output⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨need, shape⟩ := find_exact (cap (active used)) found
      split at output
      · rename_i fresh
        cases Option.some.inj output
        exact .keep used need shape fresh.1 ((ordered_eq _ _).mp fresh.2) (ih rest)
      · contradiction
    · rename_i unused
      cases Option.some.inj step
      exact .skip (Bool.eq_false_iff.mpr unused) (ih rest)

theorem scan_complete (cap : Capacity e) (uniq : Distinct e)
    (roles : e.timed = true → e.aligned = true) (written : Layout e s rows t) :
    rows.foldlM (advance e) s = some t := by
  induction written with
  | done => rfl
  | skip unused _ ih =>
    rw [List.foldlM_cons, advance, selected_eq cap, unused]
    exact ih
  | keep used needed shape fresh prior _ ih =>
    rw [List.foldlM_cons, advance, selected_eq cap, used, ite_eq_left rfl,
      roles (active used), ite_eq_left rfl, recognize (cap (active used)) uniq needed shape]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_left ⟨fresh, (ordered_eq _ _).mpr prior⟩]
    exact ih

theorem coverage_exact (e : Env) (seen : Seen) :
    covered e seen = true ↔ (e.timed = true → ∀ k, k ∈ seen ↔ required.run e k = true) := by
  cases has : e.timed with
  | false => simp [covered, has]
  | true =>
    simp only [covered, has, Bool.not_true, Bool.false_or, List.all_eq_true,
      beq_iff_eq, true_implies]
    exact ⟨fun all k => by rw [← all k (member k), decide_eq_true_eq],
      fun all k _ => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, all])⟩

theorem audit_sound (cap : Capacity e) (ok : audit e rows = true) : Census e rows := by
  unfold audit at ok
  split at ok
  · rename_i seen h
    exact ⟨seen, scan_sound cap h, (coverage_exact e seen).mp ok⟩
  · contradiction

theorem audit_complete (cap : Capacity e) (uniq : Distinct e)
    (roles : e.timed = true → e.aligned = true) (written : Census e rows) :
    audit e rows = true := by
  obtain ⟨seen, layout, full⟩ := written
  rw [audit, scan_complete cap uniq roles layout]
  exact (coverage_exact e seen).mpr full

theorem Layout.occurrence (layout : Layout e s rows t) (inside : k ∈ t) :
    k ∈ s ∨ ∃ r ∈ rows, relevant e r = true ∧ Shape e k r := by
  induction layout with
  | done => exact .inl inside
  | skip _ _ ih =>
    rcases ih inside with before | ⟨r, mem, used, shape⟩
    · exact .inl before
    · exact .inr ⟨r, .tail _ mem, used, shape⟩
  | keep used _ shape _ _ _ ih =>
    rcases ih inside with before | ⟨r, mem, keep, actual⟩
    · rcases List.mem_cons.mp before with rfl | old
      · exact .inr ⟨_, .head _, used, shape⟩
      · exact .inl old
    · exact .inr ⟨r, .tail _ mem, keep, actual⟩

theorem present (record : Census e rows) (timed : e.timed = true) (need : required.run e k = true) :
    ∃ r ∈ rows, relevant e r = true ∧ Shape e k r := by
  obtain ⟨seen, layout, all⟩ := record
  exact (layout.occurrence ((all timed k).mpr need)).resolve_left (by simp)

def isCall (e : Env) (row : Line) : Bool :=
  match row with
  | tag :: kind :: _ =>
    tag == graphTag.toList && kind == Kind.direct.tag.toList && decide (row.length = 10) && e.timed
  | _ => false

theorem timed_call (invoked : isCall e row = true) : e.timed = true := by
  match row with
  | [] | [_] => contradiction
  | _ :: _ :: _ => exact (Bool.and_eq_true_iff.mp invoked).2

/-- The common graph stores the worker's protected edge. The full
physical row, including all runtime operands, is consumed by the
separate periodic census on the same stream. -/
def project (e : Env) (row : Line) : Line :=
  if isCall e row then (physical e.ns e.main (.worker .direct e.producer)).map String.toList else row

theorem project_header (e : Env) (tag : Bytes) (other : tag ≠ graphTag.toList) (rest : Line) :
    project e (tag :: rest) = tag :: rest := by
  cases rest <;> simp [project, isCall, other]

theorem project_marker (e : Env) : project e Ali.endMarker = Ali.endMarker := by rfl

theorem project_blank (e : Env) {rows : List Line} (blank : ∀ row ∈ rows, row = []) :
    rows.map (project e) = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [List.map_cons, blank row (.head _), ih (fun r mem => blank r (.tail _ mem))]
    rfl

end Silver.Packages.ProtectedObjects.StaticTasks.Graph.Periodic
