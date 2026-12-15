module

public import Silver.StaticTaskGraph

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Policy
open PackageBindings

inductive Rule | ceiling | nontermination
  deriving DecidableEq

/-- A projection of a worker-owned check after Main_Checks. Both the
reported and checked files and coordinates must identify the declaration.
The caller still checks the solver origin and the actual text of the message. -/
structure Row where
  owner : Nat
  rule : Rule
  atSpec : Bool
  checkAtSpec : Bool
  position : Nat
  checkPosition : Nat
  proved : Bool
  unsuppressed : Bool
  exactMessage : Bool
  originalStatus : Bool

def Row.valid (workers : List Reader.Worker) (row : Row) : Bool :=
  match workers[row.owner - 1]? with
  | none => false
  | some w => decide (0 < row.owner) && row.atSpec && row.checkAtSpec &&
    decide (row.position = w.declaration.first) && decide (row.checkPosition = row.position) &&
    row.proved && row.unsuppressed && row.exactMessage && row.originalStatus

structure Witness where
  stride : Nat
  odd : Rule
  even : Rule

def witness : Witness := ⟨2, .ceiling, .nontermination⟩

def Witness.owner (w : Witness) (j : Nat) := (j + 1) / w.stride
def Witness.rule (w : Witness) (j : Nat) := if j % w.stride = 1 then w.odd else w.even
def Witness.matches (w : Witness) (j : Nat) (row : Row) : Bool :=
  decide (row.owner = w.owner j ∧ row.rule = w.rule j)

def Witness.count (w : Witness) (owns : Bool) (workers : List Reader.Worker) : Nat :=
  if owns then w.stride * workers.length else 0

/-- The append-only Found flag rejects a second matching item. It is
tested on the closing bracket, so an empty list cannot witness a slot. -/
def exact (p : Row → Bool) : List Row → Bool → Bool
  | [], found => found
  | h :: t, found => if p h then !found && exact p t true else exact p t found

theorem exact_once (p : Row → Bool) (rows : List Row) (found : Bool) :
    exact p rows found = true ↔ (rows.filter p).length + (if found then 1 else 0) = 1 := by
  induction rows generalizing found with
  | nil => cases found <;> simp [exact]
  | cons h t ih =>
    cases hit : p h <;> cases found <;> simp [exact, hit, ih] <;> omega

def checks (owns : Bool) (workers : List Reader.Worker) (rows : List Row) : Bool :=
  (owns || rows.isEmpty) && rows.all (Row.valid workers) &&
    (Graph.slots (witness.count owns workers)).all fun j => exact (witness.matches j) rows false

def index (i : Nat) : Rule → Nat
  | .ceiling => 2 * i + 1
  | .nontermination => 2 * i + 2

theorem slot_exact (i : Nat) (rule : Rule) :
    witness.owner (index i rule) = i + 1 ∧ witness.rule (index i rule) = rule := by
  cases rule <;> simp [Witness.owner, Witness.rule, witness, index] <;>
    omega

def pair (i : Nat) (rule : Rule) (row : Row) : Bool :=
  decide (row.owner = i + 1 ∧ row.rule = rule)

theorem pair_exact (i : Nat) (rule : Rule) :
    witness.matches (index i rule) = pair i rule := by
  funext row
  simp only [Witness.matches, pair, (slot_exact i rule).1, (slot_exact i rule).2]

variable {ws : List Reader.Worker} {rows : List Row}

theorem witnessed (ok : checks true ws rows = true) (i : Fin ws.length) (rule : Rule) :
    (rows.filter (pair i.val rule)).length = 1 := by
  have present : index i.val rule ∈ Graph.slots (witness.count true ws) := by
    rw [Graph.slot]
    cases rule <;> simp [Witness.count, witness, index] <;> omega
  have done := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ present
  simpa [exact_once, pair_exact] using done

theorem complete (valid : ∀ row ∈ rows, Row.valid ws row = true)
    (once : ∀ i : Fin ws.length, ∀ rule, (rows.filter (pair i.val rule)).length = 1) :
    checks true ws rows = true := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, List.all_eq_true.mpr valid⟩, ?_⟩
  refine List.all_eq_true.mpr fun j member => ?_
  have bound := Graph.slot.mp member
  simp only [Witness.count, witness, ↓reduceIte] at bound
  let i : Fin ws.length := ⟨(j - 1) / 2, by omega⟩
  let rule : Rule := if j % 2 = 1 then .ceiling else .nontermination
  have id : j = index i.val rule := by
    dsimp [i, rule]
    split <;> simp only [index] <;> omega
  rw [id, exact_once, pair_exact]
  simpa using once i rule

theorem main_empty (ok : checks false ws rows = true) : rows = [] := by
  have empty := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  simpa using empty

inductive Owner | other | unit | singleton | action (i : Nat) | worker (i : Nat)
  deriving DecidableEq
inductive Predicate | effects | aorte
  deriving DecidableEq

structure Claim where
  owner : Owner
  role : Predicate
  deriving DecidableEq

/-- Centred on the producer's active declaration ordinal. A warning
removes Effects only for that action. Neither kind of worker claim
depends on the presence of the corresponding action's Effects claim. -/
def required (owns : Bool) (actions n : Nat) (warning : Nat → Bool) : Claim → Bool
  | ⟨.other, _⟩ => false
  | ⟨.unit, .effects⟩ => !owns
  | ⟨.unit, .aorte⟩ | ⟨.singleton, .aorte⟩ => owns
  | ⟨.singleton, .effects⟩ => false
  | ⟨.action i, role⟩ => owns && decide (0 < i ∧ i ≤ actions) &&
      (decide (role = .aorte) || !warning i)
  | ⟨.worker i, _⟩ => owns && decide (0 < i ∧ i ≤ n)

def direct (owns : Bool) (ws : List Reader.Worker) : Owner → Owner → Bool
  | .worker i, .action j => owns && decide (0 < i) &&
      decide ((ws[i - 1]?).map Reader.Worker.target = some j)
  | _, _ => false

theorem direct_iff (i : Fin ws.length) (j : Nat) :
    direct true ws (.worker (i.val + 1)) (.action j) = true ↔ (ws.get i).target = j := by
  simp [direct]

def assumptions (ws : List Reader.Worker) : Claim → List Claim
  | ⟨.worker i, p⟩ =>
      match ws[i - 1]? with
      | none => []
      | some w => [⟨.action w.target, .effects⟩] ++
          (if p = .aorte then [⟨.action w.target, .aorte⟩] else [])
  | _ => []

structure Entry where
  claim : Claim
  premises : List Claim

/-- A presentation of the projected Seen array and the per-claim
assumption sets. GNATprove may permute the rows of either list. -/
structure Accepted (owns : Bool) (ws : List Reader.Worker) (actions : Nat)
    (warnings : Nat → Bool) (entries : List Entry) : Prop where
  fresh : (entries.map Entry.claim).Nodup
  seen : ∀ c, c ∈ entries.map Entry.claim ↔ required owns actions ws.length warnings c = true
  edges : ∀ e ∈ entries, e.premises.Perm (assumptions ws e.claim)

theorem worker_claim {actions warnings entries}
    (ok : Accepted true ws actions warnings entries) (i : Fin ws.length) (p : Predicate) :
    let c : Claim := ⟨.worker (i.val + 1), p⟩
    (entries.map Entry.claim).count c = 1 ∧
      ∃ e ∈ entries, e.claim = c ∧
        e.premises.Perm ([⟨.action (ws.get i).target, .effects⟩] ++
          (if p = .aorte then [⟨.action (ws.get i).target, .aorte⟩] else [])) := by
  intro c
  have present : c ∈ entries.map Entry.claim := (ok.seen c).mpr (by
    simp [required, c]
    exact i.isLt)
  obtain ⟨e, member, same⟩ := List.mem_map.mp present
  refine ⟨List.nodup_iff_count_of_mem.mp ok.fresh _ present, e, member, same, ?_⟩
  have edges := ok.edges e member
  rw [same] at edges
  simpa [c, assumptions, List.getElem?_eq_getElem i.isLt] using edges

end Silver.Packages.ProtectedObjects.StaticTasks.Policy
