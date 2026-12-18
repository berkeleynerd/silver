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

def worker (o : Ordinal) (role : Predicate) : Claim := ⟨.worker o.number, role⟩

def targets : List Target := .task (.action 1) :: operations.map Target.time

/-- Time_Owner uses the active timing row from this package inventory.
The two claim lists of that row have different predicate requirements. -/
def timeOwner (ws : List Reader.Worker) (owner : Owner) : Bool :=
  match active true ws with
  | none => false
  | some b => decide (owner = .worker b.owner.number)

/-- Direct_Target applies to every worker. Only Time_Owner can also
reference a time entity. Both arms use the same scope and token checks. -/
def permits (ws : List Reader.Worker) (claim : Claim) (item : Item) : Bool :=
  let source := claim.owner
  let name := item.target.owner
  let caller := program.caller.read source name
  let callee := program.callee.read source name
  program.policy (program.scope claim.role) name (some (atom item.role))
    (direct true ws caller callee || (timeOwner ws source && item.target.external))

variable {ws : List Reader.Worker} {b : Binding}

theorem other_owner (producer : Producer ws b) (claim : Claim)
    (other : claim.owner ≠ .worker b.owner.number) (op : Operation) (k : Predicate) :
    permits ws claim ⟨.time op, k⟩ = false := by
  have noEdge : direct true ws claim.owner .other = false := by cases claim.owner <;> rfl
  cases h : claim.role <;>
    simp [permits, Target.owner, program, Reference.Program.scope, Reference.Name.read,
      Reference.Program.policy, timeOwner, producer.selected, other, noEdge, h]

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

/-- Complete_Assumptions checks coverage at the end of each producer
list, including the empty list. The same scope also selects the expected
predicate columns on every occupied row. -/
def complete (ws : List Reader.Worker) (scope : Claim) (seen : List Cell) : Bool :=
  (!timeOwner ws scope.owner || targets.all (fun t => (row seen t).1)) &&
    rows scope.role seen

def setsFrom (ws : List Reader.Worker) (scope : Claim) : List Item → List Cell → Bool
  | [], seen => complete ws scope seen
  | x :: xs, seen =>
    (if program.rejectDuplicate then decide (cell x ∉ seen) else true) &&
      setsFrom ws scope xs (cell x :: seen)

def test (ws : List Reader.Worker) (scope : Claim) (xs : List Item) : Reference.Test → Bool
  | .workerPresent =>
    match scope.owner with
    | .worker _ => !xs.isEmpty
    | _ => true
  | .sets =>
    let origin := program.scope scope.role
    if origin = .ordinary ∨ origin = .effects then setsFrom ws scope xs [] else true
  | .everyReference => xs.all (permits ws scope)

def scanClaim (ws : List Reader.Worker) (scope : Claim) (xs : List Item) : Bool :=
  program.tests.all (test ws scope xs)

def run (ws : List Reader.Worker) (b : Binding) (role : Predicate) (xs : List Item) : Bool :=
  scanClaim ws (worker b.owner role) xs

private theorem marked (xs : List Item) (x : Item) :
    cell x ∈ xs.map cell ↔ x ∈ xs := by
  constructor
  · intro hit
    obtain ⟨⟨target, predicate⟩, member, same⟩ := List.mem_map.mp hit
    rcases x with ⟨other, role⟩
    cases predicate <;> cases role <;> cases same <;> exact member
  · exact fun member => List.mem_map.mpr ⟨x, member, rfl⟩

private theorem scan (ws : List Reader.Worker) (scope : Claim) (xs past : List Item) :
    setsFrom ws scope xs (past.map cell) = true ↔
      xs.Nodup ∧ (∀ x ∈ xs, x ∉ past) ∧
        complete ws scope ((xs.reverse ++ past).map cell) = true := by
  induction xs generalizing past with
  | nil => simp [setsFrom]
  | cons x xs ih =>
    have step := ih (x :: past)
    rw [List.map_cons] at step
    change (decide (cell x ∉ past.map cell) &&
      setsFrom ws scope xs (cell x :: past.map cell)) = true ↔ _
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

private theorem selected_target {o : Ordinal} {id : Nat}
    (target : (ws[o.number - 1]?).map Reader.Worker.target = some id) :
    (0 < o.number ∧ o.number ≤ ws.length) ∧
      ∃ w, ws[o.number - 1]? = some w ∧ w.target = id := by
  have positive : 0 < o.number := by cases o <;> decide
  cases found : ws[o.number - 1]? with
  | none => simp [found] at target
  | some w =>
    have inside := (List.getElem?_eq_some_iff.mp found).1
    exact ⟨⟨positive, by omega⟩, w, rfl, by simpa [found] using target⟩

private theorem policy (producer : Producer ws b) (role : Predicate) (x : Item) :
    permits ws (worker b.owner role) x = true ↔
      x.target ∈ targets ∧ (x.role = .effects ∨ role = .aorte) := by
  rcases x with ⟨t, k⟩
  cases t with
  | task owner =>
    have positive := (selected_target producer.target).1.1
    cases owner <;> cases role <;> cases k <;>
      simp [permits, Reference.Program.policy, Reference.Program.scope, program, worker,
        Target.owner, Reference.Name.read, atom, direct, Target.external, targets, positive,
        producer.target, eq_comm]
  | time op =>
    have member : op ∈ operations := by cases op <;> decide
    cases role <;> cases k <;>
      simp [permits, Reference.Program.policy, Reference.Program.scope, program, worker,
        Target.owner, Reference.Name.read, atom, direct, Target.external, targets,
        timeOwner, producer.selected, member]

private theorem final_sets (producer : Producer ws b) (role : Predicate) (xs : List Item)
    (allowed : ∀ x ∈ xs, x.target ∈ targets) :
    complete ws (worker b.owner role) (xs.reverse.map cell) = true ↔
      ∀ t ∈ targets, (⟨t, .effects⟩ : Item) ∈ xs ∧
        ((⟨t, .aorte⟩ : Item) ∈ xs ↔ role = .aorte) := by
  simp only [complete, timeOwner, producer.selected, worker, decide_true, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, List.all_eq_true, all_rows]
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
theorem run_iff (producer : Producer ws b) (role : Predicate) (xs : List Item) :
    run ws b role xs = true ↔ xs.Perm (requiredItems role) := by
  have sets := scan ws (worker b.owner role) xs []
  have clear : ∀ x ∈ xs, x ∉ ([] : List Item) := by simp
  rw [List.map_nil, List.append_nil, and_iff_right clear] at sets
  have checkedSets : test ws (worker b.owner role) xs .sets =
      setsFrom ws (worker b.owner role) xs [] := by cases role <;> rfl
  have unique : (requiredItems role).Nodup := by cases role <;> decide
  change [Reference.Test.workerPresent, .sets, .everyReference].all
    (test ws (worker b.owner role) xs) = true ↔ _
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, checkedSets, sets]
  change ((!xs.isEmpty) = true ∧
    (xs.Nodup ∧ complete ws (worker b.owner role) (xs.reverse.map cell) = true) ∧
    xs.all (permits ws (worker b.owner role)) = true) ↔ _
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, policy producer]
  constructor
  · rintro ⟨_, ⟨fresh, full⟩, legal⟩
    have every := (final_sets producer role xs (fun x h => (legal x h).1)).mp full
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
    apply (final_sets producer role xs (fun x h => (valid x h).1)).mpr
    intro t h
    simp only [member, h, reduceCtorEq, true_or, false_or, true_and]

/-- All task references, including an incorrect owner, stay in the
action projection. The runtime projection retains the originating claim. -/
def action? : Item → Option Claim
  | ⟨.task o, k⟩ => some ⟨o, k⟩
  | ⟨.time _, _⟩ => none

def edge? (o : Ordinal) (role : Predicate) : Item → Option Edge
  | ⟨.task _, _⟩ => none
  | ⟨.time op, k⟩ => some (edge o role op k)

def actions (xs : List Item) := xs.filterMap action?
def entry (o : Ordinal) (role : Predicate) (xs : List Item) : Entry := ⟨worker o role, actions xs⟩
def edges (o : Ordinal) (role : Predicate) (xs : List Item) := xs.filterMap (edge? o role)
def combined (o : Ordinal) (eff rte : List Item) := edges o .effects eff ++ edges o .aorte rte

def fromClaim (c : Claim) : Item := ⟨.task c.owner, c.role⟩
def fromEdge (e : Edge) : Item := ⟨.time e.target, e.role⟩

/-- Under a nonproducer scope, each marked cell for an ordinary task
reference has exactly the key used by the ordinary reference checker. -/
private def localCell (k : Reference.Key) : Cell := (.task k.1, k.2)

private theorem local_member (seen : List Reference.Key) (k : Reference.Key) :
    localCell k ∈ seen.map localCell ↔ k ∈ seen := by
  constructor
  · intro hit
    obtain ⟨⟨owner, token⟩, member, same⟩ := List.mem_map.mp hit
    cases k
    cases same
    exact member
  · exact fun hit => List.mem_map.mpr ⟨k, hit, rfl⟩

private theorem local_rows (role : Predicate) (seen : List Reference.Key) :
    rows role (seen.map localCell) =
      program.complete (program.scope role) (fun _ => false) seen := by
  have same (target : Owner) :
      row (seen.map localCell) (.task target) = Reference.row seen target := by
    have mem (t : Reference.Token) :
        (Target.task target, t) ∈ seen.map localCell ↔ (target, t) ∈ seen :=
      local_member seen (target, t)
    simp only [row, Reference.row, mem]
  simp only [rows, List.all_map, Function.comp_def, localCell, same, Reference.Program.complete]

private theorem local_sets (scope : Claim) (ordinary : timeOwner ws scope.owner = false)
    (xs : List Claim) (seen : List Reference.Key) :
    setsFrom ws scope (xs.map fromClaim) (seen.map localCell) =
      program.setsFrom (program.scope scope.role) (fun _ => false) xs seen := by
  induction xs generalizing seen with
  | nil => simp [setsFrom, complete, ordinary, local_rows, Reference.Program.setsFrom]
  | cons x xs ih =>
    have key : cell (fromClaim x) = localCell (program.key x) := rfl
    have rest := ih (program.key x :: seen)
    rw [List.map_cons] at rest
    simp only [List.map_cons, setsFrom, key, local_member, rest, Reference.Program.setsFrom]

private theorem local_scan (scope : Claim) (ordinary : timeOwner ws scope.owner = false)
    (xs : List Claim) :
    scanClaim ws scope (xs.map fromClaim) = decodedReferences true ws ⟨scope, xs⟩ := by
  have tests (t : Reference.Test) : test ws scope (xs.map fromClaim) t =
      Reference.Test.run program (fun _ => false) true ws ⟨scope, xs⟩ t := by
    cases t with
    | workerPresent =>
      cases h : scope.owner <;>
        simp [test, Reference.Test.run, Reference.workerPresent, h]
    | sets =>
      have sets := local_sets scope ordinary xs []
      rw [List.map_nil] at sets
      simp only [test, Reference.Test.run, sets]
    | everyReference =>
      have localOnly (x : Claim) :
          permits ws scope (fromClaim x) = program.permitted true ws scope x := by
        simp [permits, fromClaim, Target.owner, Target.external, Reference.Program.permitted]
      simp only [test, Reference.Test.run, List.all_map, Function.comp_def, localOnly]
  exact congrArg (List.all program.tests) (funext tests)

private theorem all_local (xs : List Item)
    (ordinary : ∀ op k, (⟨.time op, k⟩ : Item) ∉ xs) :
    xs = (actions xs).map fromClaim := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨t, k⟩
    cases t with
    | time op => exact (ordinary op k List.mem_cons_self).elim
    | task target =>
      exact congrArg (⟨.task target, k⟩ :: ·)
        (ih (fun op k member => ordinary op k (List.mem_cons_of_mem _ member)))

/-- No other claim may hide a clock edge in a discarded projection.
For those claims the complete original list must pass the ordinary scan. -/
theorem other_iff (producer : Producer ws b) (scope : Claim)
    (other : scope.owner ≠ .worker b.owner.number) (xs : List Item) :
    scanClaim ws scope xs = true ↔ xs = (actions xs).map fromClaim ∧
      decodedReferences true ws ⟨scope, actions xs⟩ = true := by
  have ordinary : timeOwner ws scope.owner = false := by simp [timeOwner, producer.selected, other]
  have same := local_scan scope ordinary (actions xs)
  constructor
  · intro checked
    have permitted : xs.all (permits ws scope) = true :=
      List.all_eq_true.mp checked .everyReference (.tail _ (.tail _ (.head _)))
    have localOnly := all_local xs (by
      intro op k hit
      have ok := List.all_eq_true.mp permitted _ hit
      rw [other_owner producer scope other] at ok
      contradiction)
    exact ⟨localOnly, same.symm.trans (by rw [← localOnly]; exact checked)⟩
  · rintro ⟨localOnly, accepted⟩
    have result := same.trans accepted
    rwa [← localOnly] at result

private theorem worker_required (o : Ordinal) (role : Predicate)
    (valid : 0 < o.number ∧ o.number ≤ ws.length) :
    required true 1 ws.length (fun _ => false) (worker o role) = true := by
  simp [worker, required, valid]

/-- The waiting caller needs one Effects edge for the entry, plus its
AoRTE edge in the AoRTE claim. The procedure and clock are excluded. -/
theorem consumer_iff (producer : Producer ws b) (o : Ordinal) (different : o ≠ b.owner)
    (called : (ws[o.number - 1]?).map Reader.Worker.target = some 2)
    (role : Predicate) (xs : List Item) :
    scanClaim ws (worker o role) xs = true ↔
      xs.Perm ([⟨.task (.action 2), .effects⟩] ++
        if role = .aorte then [⟨.task (.action 2), .aorte⟩] else []) := by
  have other : (worker o role).owner ≠ .worker b.owner.number := by
    change Owner.worker o.number ≠ Owner.worker b.owner.number
    generalize b.owner = q at different ⊢
    cases o <;> cases q <;> first | contradiction | decide
  obtain ⟨valid, w, found, target⟩ := selected_target called
  have enabled := worker_required (ws := ws) o role valid
  rw [other_iff producer _ other, decodedReferences_eq,
    references_iff (e := ⟨worker o role, actions xs⟩) enabled]
  constructor
  · rintro ⟨localOnly, action⟩
    have full := action.map fromClaim
    change ((actions xs).map fromClaim).Perm _ at full
    rw [← localOnly] at full
    cases role <;> simpa [assumptions, worker, found, target, fromClaim] using full
  · intro perm
    constructor
    · apply all_local
      intro op k hit
      have illegal := perm.mem_iff.mp hit
      cases role <;> simp at illegal
    · have projected := perm.filterMap action?
      cases role <;> simpa [actions, assumptions, worker, found, target, action?] using projected

/-- The split preserves multiplicity, even for a rejected input. It merely
moves the runtime targets behind the task targets. -/
theorem reconstruct (o : Ordinal) (role : Predicate) (xs : List Item) :
    xs.Perm ((actions xs).map fromClaim ++ (edges o role xs).map fromEdge) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    rcases x with ⟨t, k⟩
    cases t with
    | task o => exact ih.cons ⟨.task o, k⟩
    | time op => exact (ih.cons ⟨.time op, k⟩).trans List.perm_middle.symm

theorem split_iff (o : Ordinal) (role : Predicate) (xs ys : List Item) :
    xs.Perm ys ↔
      (actions xs).Perm (actions ys) ∧ (edges o role xs).Perm (edges o role ys) := by
  constructor
  · exact fun h => ⟨h.filterMap action?, h.filterMap (edge? o role)⟩
  · rintro ⟨localRows, timeRows⟩
    have merged := (localRows.map fromClaim).append (timeRows.map fromEdge)
    exact (reconstruct o role xs).trans (merged.trans (reconstruct o role ys).symm)

def belongs (o : Ordinal) (role : Predicate) (e : Edge) := decide (e.claim = worker o role)

private theorem action_list (producer : Producer ws b) (role : Predicate) :
    actions (requiredItems role) = assumptions ws (worker b.owner role) := by
  obtain ⟨_, w, found, one⟩ := selected_target producer.target
  cases role <;> simp [assumptions, worker, found, one] <;> rfl

private theorem time_list (o : Ordinal) (role : Predicate) :
    edges o role (requiredItems role) = (requiredEdges o).filter (belongs o role) := by
  cases o <;> cases role <;> decide

theorem projections (producer : Producer ws b) (role : Predicate) (xs : List Item) :
    run ws b role xs = true ↔
      (actions xs).Perm (assumptions ws (worker b.owner role)) ∧
      (edges b.owner role xs).Perm ((requiredEdges b.owner).filter (belongs b.owner role)) := by
  rw [run_iff producer, split_iff b.owner role, action_list producer, time_list]

private theorem label {o : Ordinal} {p : Predicate} {xs : List Item} {e : Edge}
    (member : e ∈ edges o p xs) : e.claim = worker o p := by
  obtain ⟨⟨t, k⟩, _, found⟩ := List.mem_filterMap.mp member
  cases t with
  | task => contradiction
  | time op => cases found; rfl

private theorem keep (o : Ordinal) (p : Predicate) (xs : List Item) :
    (edges o p xs).filter (belongs o p) = edges o p xs :=
  List.filter_eq_self.mpr (fun _ h => decide_eq_true (label h))

private theorem drop (o : Ordinal) {p q : Predicate} (different : p ≠ q) (xs : List Item) :
    (edges o p xs).filter (belongs o q) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e h same
  have eq : worker o p = worker o q := (label h).symm.trans (of_decide_eq_true same)
  exact different (congrArg Claim.role eq)

/-- Recover both exact claim-specific lists from the 15-edge table or
build the table from those lists. No order on the original rows is used. -/
theorem by_claim (o : Ordinal) (eff rte : List Item) :
    (combined o eff rte).Perm (requiredEdges o) ↔
    (edges o .effects eff).Perm ((requiredEdges o).filter (belongs o .effects)) ∧
    (edges o .aorte rte).Perm ((requiredEdges o).filter (belongs o .aorte)) := by
  constructor
  · intro h
    have left := h.filter (belongs o .effects)
    have right := h.filter (belongs o .aorte)
    rw [combined, List.filter_append, keep, drop o (p := .aorte) (q := .effects) (by decide), List.append_nil] at left
    rw [combined, List.filter_append, drop o (p := .effects) (q := .aorte) (by decide), keep, List.nil_append] at right
    exact ⟨left, right⟩
  · rintro ⟨effOk, rteOk⟩
    have all : ((requiredEdges o).filter (belongs o .effects) ++
        (requiredEdges o).filter (belongs o .aorte)).Perm (requiredEdges o) := by cases o <;> decide
    exact (effOk.append rteOk).trans all

theorem both_iff (producer : Producer ws b) (eff rte : List Item) :
    (run ws b .effects eff = true ∧ run ws b .aorte rte = true) ↔
      (actions eff).Perm (assumptions ws (worker b.owner .effects)) ∧
      (actions rte).Perm (assumptions ws (worker b.owner .aorte)) ∧
      (combined b.owner eff rte).Perm (requiredEdges b.owner) := by
  rw [projections producer, projections producer, by_claim]
  exact ⟨fun h => ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.1, h.2.2.2⟩⟩

private theorem projected (producer : Producer ws b) (role : Predicate) (xs : List Item) :
    decodedReferences true ws (entry b.owner role xs) = true ↔
      (actions xs).Perm (assumptions ws (worker b.owner role)) := by
  have enabled := worker_required (ws := ws) b.owner role (selected_target producer.target).1
  rw [decodedReferences_eq]
  exact references_iff (e := entry b.owner role xs) enabled

/-- The decoded driver's action scan and the exact time-reference part of
Records.check agree with the original combined lists in both directions. -/
theorem decoded_iff (producer : Producer ws b) (eff rte : List Item) :
    (run ws b .effects eff = true ∧ run ws b .aorte rte = true) ↔
      decodedReferences true ws (entry b.owner .effects eff) = true ∧
      decodedReferences true ws (entry b.owner .aorte rte) = true ∧
      (combined b.owner eff rte).all (Edge.permitted b.owner) = true ∧
      table (requiredEdges b.owner) (combined b.owner eff rte) = true := by
  have unique : (requiredEdges b.owner).Nodup := by cases b.owner <;> decide
  rw [both_iff producer, projected producer, projected producer, table_exact unique, List.all_eq_true]
  constructor
  · rintro ⟨left, right, perm⟩
    exact ⟨left, right, fun e h => (allowed b.owner e).mpr (perm.mem_iff.mp h), perm⟩
  · exact fun h => ⟨h.1, h.2.1, h.2.2.2⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Policy.Timed.Mixed
