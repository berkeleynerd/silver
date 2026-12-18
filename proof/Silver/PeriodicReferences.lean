module

public import Silver.PeriodicPolicy

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Policy.Timed.Mixed
open Reference (program atom Bits emptyRow)

/-! The two worker claims are decoded separately. Keep their assumptions
in the original order until the nonempty, per-entity set and permission
tests have all run. In particular, the five time entities have distinct
assumption rows even though Task_Owner maps all of them to Other. -/

inductive Target
  | task (owner : Owner)
  | time (op : Operation)
  deriving DecidableEq

def Target.owner : Target → Owner
  | .task o => o
  | .time _ => .other

def Target.external : Target → Bool
  | .task _ => false
  | .time _ => true

structure Item where
  target : Target
  role : Predicate
  deriving DecidableEq

def worker (role : Predicate) : Claim := ⟨.worker 1, role⟩

def targets : List Target := .task (.action 1) :: operations.map Target.time

def periodic (w : Reader.Worker) := (active true [w]).isSome

/-- The additional edge is restricted to the first worker of a periodic
package and a Time_Entity. The same Reference_Policy token checks and
scope test apply to both arms of the disjunction. -/
def permits (w : Reader.Worker) (claim : Claim) (item : Item) : Bool :=
  let source := claim.owner
  let name := item.target.owner
  let caller := program.caller.read source name
  let callee := program.callee.read source name
  program.policy (program.scope claim.role) name (some (atom item.role))
    (direct true [w] caller callee ||
      (periodic w && decide (source = .worker 1) && item.target.external))

def permitted (w : Reader.Worker) (role : Predicate) := permits w (worker role)

private theorem no_direct (w : Reader.Worker) (source target : Owner)
    (other : source ≠ .worker 1) : direct true [w] source target = false := by
  cases source with
  | worker i =>
    cases target with
    | action j =>
      match i with
      | 0 => rfl
      | 1 => contradiction
      | n + 2 => simp [direct]
    | _ => rfl
  | _ => rfl

/-- Neither the ordinary call edge nor the time exception grants another
owner a reference in the same worker topology. -/
theorem other_owner (w : Reader.Worker) (claim : Claim) (other : claim.owner ≠ .worker 1)
    (x : Item) : permits w claim x = false := by
  have noEdge := no_direct w claim.owner x.target.owner other
  cases h : claim.role <;>
    simp [permits, program, Reference.Program.scope, Reference.Name.read, Reference.Program.policy,
      other, noEdge, h]

abbrev Cell := Target × Reference.Token

/-- Keep the original entity identity for Add_Assumption. Only the
predicate column comes from the shared Token_Kind computation. -/
def cell (item : Item) : Cell :=
  (item.target, (program.key ⟨item.target.owner, item.role⟩).2)

def row (seen : List Cell) (t : Target) : Bits :=
  (decide ((t, Reference.Token.effects) ∈ seen), decide ((t, Reference.Token.aorte) ∈ seen),
   decide ((t, Reference.Token.post) ∈ seen))

/-- The support of Seen suffices for the universal row test. Other rows
are clear. No action or time target has a runtime postcondition. Targets
outside these classes are rejected independently by permitted. -/
def rows (role : Predicate) (seen : List Cell) : Bool :=
  seen.all fun k => decide (row seen k.1 = emptyRow ∨
    row seen k.1 = program.expected (program.scope role) false)

theorem all_rows (role : Predicate) (seen : List Cell) :
    rows role seen = true ↔
      ∀ t, row seen t = emptyRow ∨ row seen t = program.expected (program.scope role) false := by
  rw [rows, List.all_eq_true]
  constructor
  · intro checked t
    by_cases written : ∃ k ∈ seen, k.1 = t
    · obtain ⟨k, member, rfl⟩ := written
      exact of_decide_eq_true (checked k member)
    · have clear (token : Reference.Token) : (t, token) ∉ seen := fun h => written ⟨_, h, rfl⟩
      exact .inl (by simp [row, emptyRow, clear])
  · exact fun h k _ => decide_eq_true (h k.1)

def complete (w : Reader.Worker) (role : Predicate) (seen : List Cell) : Bool :=
  (!periodic w || seen.isEmpty || targets.all (fun t => (row seen t).1)) &&
    rows role seen

def setsFrom (w : Reader.Worker) (role : Predicate) : List Item → List Cell → Bool
  | [], seen => complete w role seen
  | x :: xs, seen =>
    (if program.rejectDuplicate then decide (cell x ∉ seen) else true) &&
      setsFrom w role xs (cell x :: seen)

def test (w : Reader.Worker) (role : Predicate) (xs : List Item) : Reference.Test → Bool
  | .workerPresent => !xs.isEmpty
  | .sets =>
    let origin := program.scope role
    if origin = .ordinary ∨ origin = .effects then setsFrom w role xs [] else true
  | .everyReference => xs.all (permitted w role)

def run (w : Reader.Worker) (role : Predicate) (xs : List Item) : Bool :=
  program.tests.all (test w role xs)

private theorem marked (xs : List Item) (x : Item) :
    cell x ∈ xs.map cell ↔ x ∈ xs := by
  constructor
  · intro hit
    obtain ⟨⟨target, predicate⟩, member, same⟩ := List.mem_map.mp hit
    rcases x with ⟨other, role⟩
    cases predicate <;> cases role <;> cases same <;> exact member
  · exact fun member => List.mem_map.mpr ⟨x, member, rfl⟩

private theorem scan (w : Reader.Worker) (role : Predicate) (xs past : List Item) :
    setsFrom w role xs (past.map cell) = true ↔
      xs.Nodup ∧ (∀ x ∈ xs, x ∉ past) ∧
        complete w role ((xs.reverse ++ past).map cell) = true := by
  induction xs generalizing past with
  | nil => simp [setsFrom]
  | cons x xs ih =>
    have step := ih (x :: past)
    rw [List.map_cons] at step
    change (decide (cell x ∉ past.map cell) &&
      setsFrom w role xs (cell x :: past.map cell)) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, not_congr (marked past x), step,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.nodup_cons]
    simp only [List.mem_cons]
    grind

private theorem row_eq (xs : List Item) (t : Target) :
    row (xs.reverse.map cell) t =
      (decide ((⟨t, .effects⟩ : Item) ∈ xs), decide ((⟨t, .aorte⟩ : Item) ∈ xs), false) := by
  have noPost : (t, Reference.Token.post) ∉ xs.reverse.map cell := by
    intro hit
    obtain ⟨⟨_, role⟩, _, same⟩ := List.mem_map.mp hit
    cases role <;> cases same
  have eff : (t, Reference.Token.effects) ∈ xs.reverse.map cell ↔ (⟨t, .effects⟩ : Item) ∈ xs :=
    (marked xs.reverse ⟨t, .effects⟩).trans List.mem_reverse
  have rte : (t, Reference.Token.aorte) ∈ xs.reverse.map cell ↔ (⟨t, .aorte⟩ : Item) ∈ xs :=
    (marked xs.reverse ⟨t, .aorte⟩).trans List.mem_reverse
  simp only [row, eff, rte, noPost, decide_false]

private theorem exact_row (xs : List Item) (role : Predicate) (t : Target) :
    row (xs.reverse.map cell) t = program.expected (program.scope role) false ↔
      (⟨t, .effects⟩ : Item) ∈ xs ∧ ((⟨t, .aorte⟩ : Item) ∈ xs ↔ role = .aorte) := by
  rw [row_eq]
  cases role <;> simp [Reference.Program.expected, Reference.Program.scope, program, Reference.Need.test]

variable {w : Reader.Worker}

private theorem enabled (positive : w.timing.periodMS ≠ 0) : periodic w = true := by
  simp [periodic, active, positive]

private theorem policy (positive : w.timing.periodMS ≠ 0) (sole : w.target = 1)
    (role : Predicate) (x : Item) :
    permitted w role x = true ↔ x.target ∈ targets ∧ (x.role = .effects ∨ role = .aorte) := by
  rcases x with ⟨t, k⟩
  cases t with
  | task owner =>
    cases owner <;> cases role <;> cases k <;>
      simp [permitted, permits, Reference.Program.policy, Reference.Program.scope, program, worker,
        Target.owner, Reference.Name.read, atom, direct, Target.external, targets, sole, eq_comm]
  | time op =>
    have member : op ∈ operations := by cases op <;> decide
    cases role <;> cases k <;>
      simp [permitted, permits, Reference.Program.policy, Reference.Program.scope, program, worker,
        Target.owner, Reference.Name.read, atom, direct, Target.external, targets, enabled positive, member]

private theorem final_sets (positive : w.timing.periodMS ≠ 0) (role : Predicate) (xs : List Item)
    (present : xs ≠ []) (allowed : ∀ x ∈ xs, x.target ∈ targets) :
    complete w role (xs.reverse.map cell) = true ↔
      ∀ t ∈ targets, (⟨t, .effects⟩ : Item) ∈ xs ∧
        ((⟨t, .aorte⟩ : Item) ∈ xs ↔ role = .aorte) := by
  have written : (xs.reverse.map cell).isEmpty = false := by simp [present]
  simp only [complete, enabled positive, written, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true, all_rows]
  constructor
  · rintro ⟨coverage, full⟩ t member
    have hit := coverage t member
    have occupied : row (xs.reverse.map cell) t ≠ emptyRow := fun h =>
      Bool.false_ne_true ((congrArg Prod.fst h).symm.trans hit)
    exact (exact_row xs role t).mp ((full t).resolve_left occupied)
  · intro correct
    constructor
    · intro t member
      rw [row_eq]
      exact decide_eq_true (correct t member).1
    · intro t
      by_cases member : t ∈ targets
      · exact .inr ((exact_row xs role t).mpr (correct t member))
      · have clear (k : Predicate) : (⟨t, k⟩ : Item) ∉ xs := fun h => member (allowed _ h)
        exact .inl (by rw [row_eq]; simp [clear, emptyRow])

def requiredItems (role : Predicate) : List Item :=
  targets.flatMap fun t =>
    [⟨t, .effects⟩] ++ if role = .aorte then [⟨t, .aorte⟩] else []

private theorem required_iff (role : Predicate) (x : Item) :
    x ∈ requiredItems role ↔ x.target ∈ targets ∧ (x.role = .effects ∨ role = .aorte) := by
  rcases x with ⟨t, k⟩
  cases k <;> cases role <;> simp [requiredItems]

/-- The original mixed list contains each required target/predicate
exactly once. Nonemptiness of the full list alone would allow an omitted
action or an omitted time operation. Complete_Assumptions prevents both. -/
theorem run_iff (positive : w.timing.periodMS ≠ 0) (sole : w.target = 1)
    (role : Predicate) (xs : List Item) :
    run w role xs = true ↔ xs.Perm (requiredItems role) := by
  have sets := scan w role xs []
  have clear : ∀ x ∈ xs, x ∉ ([] : List Item) := by simp
  rw [List.map_nil, List.append_nil, and_iff_right clear] at sets
  have checkedSets : test w role xs .sets = setsFrom w role xs [] := by cases role <;> rfl
  have unique : (requiredItems role).Nodup := by cases role <;> decide
  change [Reference.Test.workerPresent, .sets, .everyReference].all (test w role xs) = true ↔ _
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, checkedSets, sets]
  change ((!xs.isEmpty) = true ∧ (xs.Nodup ∧ complete w role (xs.reverse.map cell) = true) ∧
    xs.all (permitted w role) = true) ↔ _
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, policy positive sole]
  constructor
  · rintro ⟨present, ⟨fresh, full⟩, legal⟩
    have every := (final_sets positive role xs present (fun x h => (legal x h).1)).mp full
    apply (List.perm_ext_iff_of_nodup fresh unique).mpr
    intro x
    rw [required_iff]
    refine ⟨legal x, ?_⟩
    rcases x with ⟨t, k⟩
    rintro ⟨member, allowed⟩
    cases k with
    | effects => exact (every t member).1
    | aorte => exact (every t member).2.mpr (allowed.resolve_left (by simp))
  · intro perm
    have member (x : Item) := perm.mem_iff.trans (required_iff role x)
    have present := List.ne_nil_of_mem ((member ⟨.task (.action 1), .effects⟩).mpr
      ⟨List.mem_cons_self, .inl rfl⟩)
    have valid := fun x => (member x).mp
    refine ⟨present, ⟨perm.nodup_iff.mpr unique, ?_⟩, valid⟩
    apply (final_sets positive role xs present (fun x h => (valid x h).1)).mpr
    intro t h
    simp only [member, h, reduceCtorEq, true_or, false_or, true_and]

/-- All task references, including an incorrect owner, stay in the
action projection. The runtime projection retains the originating claim. -/
def action? : Item → Option Claim
  | ⟨.task o, k⟩ => some ⟨o, k⟩
  | ⟨.time _, _⟩ => none

def edge? (role : Predicate) : Item → Option Edge
  | ⟨.task _, _⟩ => none
  | ⟨.time op, k⟩ => some (edge role op k)

def actions (xs : List Item) := xs.filterMap action?
def entry (role : Predicate) (xs : List Item) : Entry := ⟨worker role, actions xs⟩
def edges (role : Predicate) (xs : List Item) := xs.filterMap (edge? role)
def combined (eff rte : List Item) := edges .effects eff ++ edges .aorte rte

def fromClaim (c : Claim) : Item := ⟨.task c.owner, c.role⟩
def fromEdge (e : Edge) : Item := ⟨.time e.target, e.role⟩

/-- The split preserves multiplicity, even for a rejected input. It merely
moves the runtime targets behind the task targets. -/
theorem reconstruct (role : Predicate) (xs : List Item) :
    xs.Perm ((actions xs).map fromClaim ++ (edges role xs).map fromEdge) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    rcases x with ⟨t, k⟩
    cases t with
    | task o => exact ih.cons ⟨.task o, k⟩
    | time op => exact (ih.cons ⟨.time op, k⟩).trans List.perm_middle.symm

theorem split_iff (role : Predicate) (xs ys : List Item) :
    xs.Perm ys ↔
      (actions xs).Perm (actions ys) ∧ (edges role xs).Perm (edges role ys) := by
  constructor
  · exact fun h => ⟨h.filterMap action?, h.filterMap (edge? role)⟩
  · rintro ⟨localRows, timeRows⟩
    have merged := (localRows.map fromClaim).append (timeRows.map fromEdge)
    exact (reconstruct role xs).trans (merged.trans (reconstruct role ys).symm)

def belongs (role : Predicate) (e : Edge) := decide (e.claim = worker role)

private theorem action_list (sole : w.target = 1) (role : Predicate) :
    actions (requiredItems role) = assumptions [w] (worker role) := by
  cases role <;> simp [assumptions, worker, sole] <;> rfl

private theorem time_list (role : Predicate) :
    edges role (requiredItems role) = requiredEdges.filter (belongs role) := by
  cases role <;> decide

theorem projections (positive : w.timing.periodMS ≠ 0) (sole : w.target = 1)
    (role : Predicate) (xs : List Item) :
    run w role xs = true ↔
      (actions xs).Perm (assumptions [w] (worker role)) ∧
      (edges role xs).Perm (requiredEdges.filter (belongs role)) := by
  rw [run_iff positive sole, split_iff role, action_list sole, time_list]

private theorem label {p : Predicate} {xs : List Item} {e : Edge}
    (member : e ∈ edges p xs) : e.claim = worker p := by
  obtain ⟨⟨t, k⟩, _, found⟩ := List.mem_filterMap.mp member
  cases t with
  | task => contradiction
  | time op => cases found; rfl

private theorem keep (p : Predicate) (xs : List Item) :
    (edges p xs).filter (belongs p) = edges p xs :=
  List.filter_eq_self.mpr (fun _ h => decide_eq_true (label h))

private theorem drop {p q : Predicate} (different : p ≠ q) (xs : List Item) :
    (edges p xs).filter (belongs q) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e h same
  have eq : worker p = worker q := (label h).symm.trans (of_decide_eq_true same)
  exact different (congrArg Claim.role eq)

/-- Recover both exact claim-specific lists from the 15-edge table or
build the table from those lists. No order on the original rows is used. -/
theorem by_claim (eff rte : List Item) :
    (combined eff rte).Perm requiredEdges ↔
    (edges .effects eff).Perm (requiredEdges.filter (belongs .effects)) ∧
    (edges .aorte rte).Perm (requiredEdges.filter (belongs .aorte)) := by
  constructor
  · intro h
    have left := h.filter (belongs .effects)
    have right := h.filter (belongs .aorte)
    rw [combined, List.filter_append, keep, drop (p := .aorte) (q := .effects) (by decide), List.append_nil] at left
    rw [combined, List.filter_append, drop (p := .effects) (q := .aorte) (by decide), keep, List.nil_append] at right
    exact ⟨left, right⟩
  · rintro ⟨effOk, rteOk⟩
    have all : (requiredEdges.filter (belongs .effects) ++
        requiredEdges.filter (belongs .aorte)).Perm requiredEdges := by decide
    exact (effOk.append rteOk).trans all

theorem both_iff (positive : w.timing.periodMS ≠ 0) (sole : w.target = 1)
    (eff rte : List Item) :
    (run w .effects eff = true ∧ run w .aorte rte = true) ↔
      (actions eff).Perm (assumptions [w] (worker .effects)) ∧
      (actions rte).Perm (assumptions [w] (worker .aorte)) ∧
      (combined eff rte).Perm requiredEdges := by
  rw [projections positive sole, projections positive sole, by_claim]
  exact ⟨fun h => ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.1, h.2.2.2⟩⟩

private theorem projected (w : Reader.Worker) (role : Predicate) (xs : List Item) :
    decodedReferences true [w] (entry role xs) = true ↔
      (actions xs).Perm (assumptions [w] (worker role)) := by
  have enabled : required true 1 [w].length (fun _ => false) (entry role xs).claim = true := rfl
  rw [decodedReferences_eq]
  exact references_iff enabled

/-- The decoded driver's action scan and the exact time-reference part of
Records.check agree with the original combined lists in both directions. -/
theorem decoded_iff (positive : w.timing.periodMS ≠ 0) (sole : w.target = 1)
    (eff rte : List Item) :
    (run w .effects eff = true ∧ run w .aorte rte = true) ↔
      decodedReferences true [w] (entry .effects eff) = true ∧
      decodedReferences true [w] (entry .aorte rte) = true ∧
      (combined eff rte).all Edge.permitted = true ∧
      table requiredEdges (combined eff rte) = true := by
  have unique : requiredEdges.Nodup := by decide
  rw [both_iff positive sole, projected, projected, table_exact unique, List.all_eq_true]
  constructor
  · rintro ⟨left, right, perm⟩
    exact ⟨left, right, fun e h => (allowed e).mpr (perm.mem_iff.mp h), perm⟩
  · exact fun h => ⟨h.1, h.2.1, h.2.2.2⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Policy.Timed.Mixed
