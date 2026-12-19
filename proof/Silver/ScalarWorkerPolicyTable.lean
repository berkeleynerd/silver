module

public import Silver.ScalarWorkerPolicy

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report
open StaticTasks.Policy

private theorem scan_iff (es : List Entry) (seen actual : List Claim) :
    scan es seen = some actual ↔ actual = (es.map Entry.claim).reverse ++ seen ∧
      (es.map Entry.claim).Nodup ∧ ∀ c ∈ es.map Entry.claim, c ∉ seen := by
  induction es generalizing seen with
  | nil => simp [scan, eq_comm]
  | cons e es ih =>
    by_cases old : e.claim ∈ seen
    · simp [scan, old]
    · rw [scan, ite_eq_right old, ih]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.nodup_cons, List.mem_cons]
      grind

def closeTable (owns first : Bool) (flow : List Diagnostic) (seen : List Claim) : Bool :=
  seen.all (fun c => decide (c ∈ table)) &&
    table.all fun c => decide (c ∈ seen) == (cell c).test owns 3 2 first flow

theorem close_iff (owns first : Bool) (flow : List Diagnostic) (seen : List Claim) :
    closeTable owns first flow seen = true ↔
      ∀ c, c ∈ seen ↔ c ∈ requiredClaims owns first flow := by
  simp only [closeTable, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨inside, same⟩ c
    have atCell (h : c ∈ table) :=
      (Bool.eq_iff_iff.mp (same c h)).trans (scalar_cell owns first flow c)
    exact ⟨fun h => (atCell (of_decide_eq_true (inside c h))).mp (decide_eq_true h),
      fun h => of_decide_eq_true ((atCell ((inventory owns first flow).2 h)).mpr h)⟩
  · intro all
    exact ⟨fun c h => decide_eq_true ((inventory owns first flow).2 ((all c).mp h)),
      fun c _ => Bool.eq_iff_iff.mpr
        ((show decide (c ∈ seen) = true ↔ c ∈ seen from
          ⟨of_decide_eq_true, decide_eq_true⟩).trans
          ((all c).trans (scalar_cell owns first flow c).symm))⟩

def checkEntries (owns first : Bool) (flow : List Diagnostic) (es : List Entry) : Bool :=
  match scan es [] with
  | none => false
  | some seen => closeTable owns first flow seen && es.all (references owns first)

/-- The claim scan, terminal Boolean array and reference scans are
independent of report order at both levels. -/
theorem entries_iff (owns first : Bool) (flow : List Diagnostic) (es : List Entry) :
    checkEntries owns first flow es = true ↔
      (es.map Entry.claim).Perm (requiredClaims owns first flow) ∧
      ∀ e ∈ es, e.premises.Perm (premises owns first e.claim) := by
  have unique := (inventory owns first flow).1
  constructor
  · intro accepted
    unfold checkEntries at accepted
    cases h : scan es [] with
    | none => simp [h] at accepted
    | some seen =>
      obtain ⟨rfl, fresh, _⟩ := (scan_iff es [] seen).mp h
      simp only [h, Bool.and_eq_true, close_iff, List.append_nil, List.mem_reverse,
        List.all_eq_true] at accepted
      exact ⟨(List.perm_ext_iff_of_nodup fresh unique).mpr accepted.1,
        fun e member => (references_iff owns first flow e
          ((accepted.1 _).mp (List.mem_map.mpr ⟨e, member, rfl⟩))).mp (accepted.2 e member)⟩
  · rintro ⟨perm, edges⟩
    have h := (scan_iff es [] ((es.map Entry.claim).reverse ++ [])).mpr
      ⟨rfl, perm.nodup_iff.mpr unique, by simp⟩
    rw [checkEntries, h]
    simp only [Bool.and_eq_true, close_iff, List.append_nil, List.mem_reverse, List.all_eq_true]
    exact ⟨fun _ => perm.mem_iff, fun e hit =>
      (references_iff owns first flow e (perm.mem_iff.mp
        (List.mem_map.mpr ⟨e, hit, rfl⟩))).mpr (edges e hit)⟩

theorem canonical (owns first : Bool) (flow : List Diagnostic) :
    checkEntries owns first flow ((requiredClaims owns first flow).map
      fun c => ⟨c, premises owns first c⟩) = true := by
  rw [entries_iff]
  constructor
  · simp [List.map_map, Function.comp_def]
  · intro e h
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
    exact List.Perm.refl _

theorem computing_edges (s : Source) (flow : List Diagnostic) (es : List Entry)
    (accepted : checkEntries true s.workerFirst flow es = true) :
    ∃ e ∈ es, e.claim = ⟨task s.workerFirst, .aorte⟩ ∧
      e.premises.Perm [⟨taker, .effects⟩, ⟨taker, .aorte⟩, ⟨helper, .effects⟩,
        ⟨helper, .aorte⟩, ⟨publisher, .effects⟩, ⟨publisher, .aorte⟩] := by
  obtain ⟨claims, edges⟩ := (entries_iff _ _ _ _).mp accepted
  have hit : (⟨task s.workerFirst, .aorte⟩ : Claim) ∈ requiredClaims true s.workerFirst flow := by
    cases s.workerFirst <;> simp [requiredClaims, task]
  obtain ⟨e, inList, key⟩ := List.mem_map.mp (claims.mem_iff.mpr hit)
  refine ⟨e, inList, key, ?_⟩
  have complete := edges e inList
  rw [key] at complete
  cases h : s.workerFirst <;> rw [h] at complete <;> exact complete

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report
