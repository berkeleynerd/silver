module

public import Silver.PeriodicPolicy

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Policy.Timed.Witnesses

/-! The worker rows of JSON_proof stay in input order through Main_Checks
and all the Exact_Witness passes. The common SPARK policy resolves the
entity and rule, rejects unsupported worker rules and checks the raw
coordinates, status and message. The two constructors retain the fields
of the three supported rule kinds, including failed checks. -/

inductive Item
  | declaration (row : Row)
  | range (row : RangeRow)

def Item.owner : Item → Nat
  | .declaration r => r.owner
  | .range r => r.owner

def Item.position : Item → Nat
  | .declaration r => r.position
  | .range r => r.position

def Item.hasRule (rule : Rule) : Item → Bool
  | .declaration r => decide (r.rule = rule)
  | .range _ => false

/-- Application_Check_Site on decoded worker rows. The declaration
and range checks include both reported and checked locations. -/
def site (owns : Bool) (ws : List Reader.Worker) (timing : Option Binding) : Item → Bool
  | .declaration r => owns && r.valid ws
  | .range r => timing.any (fun t => r.valid t)

/-- Offsets from Ceiling_Witness. The ordinal and rule use the same
stride and parity choices as Witness.render. -/
def declarationMatch (j : Nat) (x : Item) : Bool :=
  decide (j ≤ 4) && decide (x.owner = witness.owner j) && x.hasRule (witness.rule j)

/-- Worker_Proof receives the two rule comparisons separately. Its time
branch tests the owner and both exclusions before looking up Time_Slot. -/
def workerProof (base : Nat) (timing : Option Binding) (j : Nat) : Item → Bool :=
  match timing with
  | some t =>
    if j > base then fun x =>
      decide (x.owner = t.owner.number) && !x.hasRule .ceiling && !x.hasRule .nontermination &&
        decide (slot t.timing x.position = j - base)
    else declarationMatch j
  | none => declarationMatch j

/-- List_OK for Exact_Witness. A second hit fails immediately and the
closing bracket tests Found, including on an empty input. -/
def scan (p : Item → Bool) : List Item → Bool → Bool
  | [], found => found
  | x :: xs, found => if p x then !found && scan p xs true else scan p xs found

theorem exact_once (p : Item → Bool) (xs : List Item) (found : Bool) :
    scan p xs found = true ↔ xs.countP p + (if found then 1 else 0) = 1 := by
  induction xs generalizing found with
  | nil => cases found <;> simp [scan]
  | cons x xs ih =>
    cases hit : p x <;> cases found <;> simp [scan, hit, ih] <;> omega

def runFor (owns : Bool) (ws : List Reader.Worker) (xs : List Item) : Bool :=
  let timing := active owns ws
  let base := witness.count owns ws
  let count := base + (if timing.isSome then 5 else 0)
  xs.all (site owns ws timing) &&
    (Graph.slots count).all fun j => scan (workerProof base timing j) xs false

def Item.declaration? : Item → Option Row
  | .declaration r => some r
  | .range _ => none

def Item.range? : Item → Option RangeRow
  | .declaration _ => none
  | .range r => some r

def declarations (xs : List Item) := xs.filterMap Item.declaration?
def ranges (xs : List Item) := xs.filterMap Item.range?

/-- The ordered projections preserve all rows and their multiplicities,
including rows from a rejected list. -/
theorem reconstruct (xs : List Item) :
    xs.Perm ((declarations xs).map Item.declaration ++ (ranges xs).map Item.range) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    cases x with
    | declaration r => exact ih.cons (.declaration r)
    | range r => exact (ih.cons (.range r)).trans List.perm_middle.symm

private theorem sites (owns : Bool) (ws : List Reader.Worker) (timing : Option Binding)
    (xs : List Item) :
    xs.all (site owns ws timing) = true ↔
      ((owns || (declarations xs).isEmpty) && (declarations xs).all (Row.valid ws)) = true ∧
      (ranges xs).all (fun r => timing.any (fun t => r.valid t)) = true := by
  induction xs with
  | nil => simp [declarations, ranges]
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true, ih]
    cases x with
    | declaration r =>
      cases owns <;> simp [site, declarations, ranges, Item.declaration?, Item.range?, and_assoc]
    | range r =>
      simp [site, declarations, ranges, Item.declaration?, Item.range?, and_left_comm]

private theorem declaration_scan (j : Nat) (bound : j ≤ 4) (xs : List Item) :
    scan (declarationMatch j) xs false = true ↔
      Policy.exact (witness.matches j) (declarations xs) false = true := by
  have count : xs.countP (declarationMatch j) = (declarations xs).countP (witness.matches j) := by
    rw [declarations, List.countP_filterMap]
    apply List.countP_congr
    intro x _
    cases x <;> simp [declarationMatch, bound, Item.owner, Item.hasRule,
      Item.declaration?, Witness.matches]
    exact fun _ => decide_eq_true_iff
  rw [exact_once, Policy.exact_once, count, List.countP_eq_length_filter]

private theorem declaration_scans (timing : Option Binding) (xs : List Item) (n : Nat)
    (small : n ≤ 4) :
    (Graph.slots n).all (fun j => scan (workerProof n timing j) xs false) =
      (Graph.slots n).all (fun j => Policy.exact (witness.matches j) (declarations xs) false) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun j => forall_congr' fun member => ?_
  have bound := (Graph.slot.mp member).2
  have rule : workerProof n timing j = declarationMatch j := by
    cases timing with
    | none => rfl
    | some t =>
      have skip : ¬ j > n := Nat.not_lt.mpr bound
      simp [workerProof, skip]
  rw [rule]
  exact declaration_scan j (Nat.le_trans bound small) xs

/-- Main requires no worker rows. On an ordinary package the original
declaration checks suffice, and any worker range row is rejected. -/
theorem untimed_iff {owns : Bool} {ws : List Reader.Worker}
    (ordinary : active owns ws = none) (bounded : ws.length ≤ 2) (xs : List Item) :
    runFor owns ws xs = true ↔
      checks owns ws (declarations xs) = true ∧ ranges xs = [] := by
  have small : witness.count owns ws ≤ 4 := by
    cases owns <;> simp [Witness.count, witness] <;> omega
  have empty : (ranges xs).all (fun r => (none : Option Binding).any
      (fun t => r.valid t)) = true ↔ ranges xs = [] := by
    cases ranges xs <;> simp
  unfold runFor
  rw [ordinary]
  change (xs.all (site owns ws none) &&
    (Graph.slots (witness.count owns ws)).all (fun j => scan (workerProof (witness.count owns ws) none j) xs false)) = true ↔ _
  rw [Bool.and_eq_true, sites, empty, declaration_scans none xs _ small]
  simp only [checks, Bool.and_eq_true]
  exact and_right_comm

private theorem time_scan {t : Binding} (base : Nat) {xs : List Item} {j : Nat}
    (positive : 0 < j) (valid : ∀ r ∈ ranges xs, r.valid t = true) :
    scan (workerProof base (some t) (base + j)) xs false = true ↔
      ((ranges xs).map (fun r => slot t.timing r.position)).count j = 1 := by
  have after : base + j > base := by omega
  have count : xs.countP (workerProof base (some t) (base + j)) =
      ((ranges xs).map (fun r => slot t.timing r.position)).count j := by
    rw [List.count_eq_countP, List.countP_map, ranges, List.countP_filterMap]
    apply List.countP_congr
    intro x member
    cases x with
    | declaration r =>
      cases rule : r.rule <;> simp [workerProof, after, Item.hasRule, rule, Item.range?]
    | range r =>
      have checked := valid r (List.mem_filterMap.mpr ⟨.range r, member, rfl⟩)
      simp only [RangeRow.valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checked
      simp [workerProof, after, Item.owner, checked.1, Item.hasRule, Item.position, Item.range?]
  simp only [exact_once, count, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem supported (t : Reader.Timing) (p : Nat) :
    slot t p ∈ 0 :: slots := by
  unfold slot
  repeat' first | split | decide

/-- Main_Checks excludes zero, so there is no extra bucket outside
1 through 5. Each in-range multiplicity is tested on the original list. -/
private theorem time_scans {t : Binding} (base : Nat) {xs : List Item}
    (valid : ∀ r ∈ ranges xs, r.valid t = true) :
    slots.all (fun j => scan (workerProof base (some t) (base + j)) xs false) = true ↔
      ((ranges xs).map (fun r => slot t.timing r.position)).Perm slots := by
  let actual := (ranges xs).map (fun r => slot t.timing r.position)
  have each (j : Nat) (member : j ∈ slots) :
      scan (workerProof base (some t) (base + j)) xs false = true ↔ actual.count j = slots.count j := by
    have after : 0 < j := by simp [slots] at member; omega
    rw [time_scan base after valid, List.nodup_iff_count_of_mem.mp slots_distinct _ member]
  rw [List.all_eq_true, List.perm_iff_count]
  constructor
  · intro checked j
    by_cases member : j ∈ slots
    · exact (each j member).mp (checked j member)
    · have missing : j ∉ actual := by
        intro present
        obtain ⟨r, h, rfl⟩ := List.mem_map.mp present
        have nz := of_decide_eq_true (Bool.and_eq_true_iff.mp (valid r h)).2
        exact member ((List.mem_cons.mp (supported t.timing r.position)).resolve_left nz)
      exact (List.count_eq_zero_of_not_mem missing).trans (List.count_eq_zero_of_not_mem member).symm
  · exact fun counts j member => (each j member).mpr (counts j)

/-- No ordering or success premise is imposed on the input. Even a
declaration whose numeric offset coincides with a time site contributes
only to its own declaration pass. -/
theorem run_iff {ws : List Reader.Worker} {b : Binding} (role : Producer ws b) (xs : List Item) :
    runFor true ws xs = true ↔
      checks true ws (declarations xs) = true ∧
      (∀ row ∈ ranges xs, row.valid b = true) ∧
      ((ranges xs).map (fun row => slot b.timing row.position)).Perm slots := by
  let base := witness.count true ws
  have arity : base = 2 ∨ base = 4 := by
    rcases role.count with h | h <;> simp [base, Witness.count, witness, h]
  have split : Graph.slots (base + 5) =
      Graph.slots base ++ slots.map (base + ·) := by
    rcases arity with h | h <;> rw [h] <;> rfl
  unfold runFor
  rw [role.selected]
  change (xs.all (site true ws (some b)) &&
    (Graph.slots (base + 5)).all (fun j => scan (workerProof base (some b) j) xs false)) = true ↔ _
  rw [split, List.all_append, declaration_scans (some b) xs base (by omega),
    List.all_map, Bool.and_eq_true, sites]
  simp only [checks, Bool.and_eq_true, List.all_eq_true, Option.any_some, Function.comp_apply]
  constructor
  · rintro ⟨⟨decl, valid⟩, pair, timed⟩
    exact ⟨⟨decl, pair⟩, valid, (time_scans base valid).mp (List.all_eq_true.mpr timed)⟩
  · rintro ⟨⟨decl, pair⟩, valid, timed⟩
    exact ⟨⟨decl, valid⟩, pair, List.all_eq_true.mp ((time_scans base valid).mpr timed)⟩

theorem decoded_iff {ws : List Reader.Worker} {b : Binding} (role : Producer ws b) (xs : List Item) :
    runFor true ws xs = true ↔
      checks true ws (declarations xs) = true ∧
      (ranges xs).all (RangeRow.valid b) = true ∧
      table slots ((ranges xs).map (fun row => slot b.timing row.position)) = true := by
  rw [run_iff role, List.all_eq_true, table_exact slots_distinct]

end Silver.Packages.ProtectedObjects.StaticTasks.Policy.Timed.Witnesses
