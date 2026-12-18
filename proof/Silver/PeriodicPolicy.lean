module

public import Silver.StaticTaskDispatch

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Policy.Timed

/-! Split the decoded application arrays by disjoint rule and target classes.
The existing declaration proof and action-reference scans consume their
original projections. All worker Range_Check rows, a-reatim dependencies
and corresponding references are accounted for here. Entity resolution,
SPARK coverage, file decoding and the raw/string relation remain the
common SPARK checks. The projection makes no assumption about row order. -/

/-- The declaration determines the owner of the five sites. A peer
may precede the procedure caller. -/
inductive Ordinal
  | first
  | second
  deriving DecidableEq

def Ordinal.number : Ordinal → Nat
  | .first => 1
  | .second => 2

structure Binding where
  owner : Ordinal
  timing : Reader.Timing

def active : Bool → List Reader.Worker → Option Binding
  | true, [w] => if w.timing.periodMS = 0 then none else some ⟨.first, w.timing⟩
  | true, [u, v] =>
    if u.timing.periodMS ≠ 0 then some ⟨.first, u.timing⟩
    else if v.timing.periodMS = 0 then none else some ⟨.second, v.timing⟩
  | _, _ => none

/-- Original procedure caller and its actual timing sites. -/
structure Producer (ws : List Reader.Worker) (b : Binding) : Prop where
  selected : active true ws = some b
  target : (ws[b.owner.number - 1]?).map Reader.Worker.target = some 1
  count : ws.length = 1 ∨ ws.length = 2

/-- Time_Slot is relative to the end of all declaration pairs.
Ambiguous offsets cannot supply all five witnesses. -/
def slot (t : Reader.Timing) (pos : Nat) : Nat :=
  if pos = 0 then 0
  else if pos = t.milliseconds then 1
  else if pos = t.marginMinus then 2
  else if pos = t.seconds then 3
  else if pos = t.periodMinus then 4
  else if pos = t.addition then 5
  else 0

def positions (t : Reader.Timing) :=
  [t.milliseconds, t.marginMinus, t.seconds, t.periodMinus, t.addition]

def slots := [1, 2, 3, 4, 5]

theorem slots_distinct : slots.Nodup := by decide

structure RangeRow where
  owner : Nat
  atBody : Bool
  checkAtBody : Bool
  position : Nat
  checkPosition : Nat
  proved : Bool
  unsuppressed : Bool
  exactMessage : Bool
  originalStatus : Bool

def RangeRow.valid (t : Binding) (r : RangeRow) : Bool :=
  decide (r.owner = t.owner.number) && r.atBody && r.checkAtBody && decide (r.checkPosition = r.position) &&
    r.proved && r.unsuppressed && r.exactMessage && r.originalStatus && decide (slot t.timing r.position ≠ 0)

inductive Operation | add | subtract | clock | milliseconds | seconds
  deriving DecidableEq, Repr

def operations : List Operation := [.add, .subtract, .clock, .milliseconds, .seconds]

def Operation.line : Operation → Nat
  | .add => 73
  | .subtract => 77
  | .clock => 69
  | .milliseconds => 127
  | .seconds => 130

structure Declaration where
  operation : Operation
  file : String
  line : Nat
  column : Nat
  covered : Bool
  deriving DecidableEq

def declaration (op : Operation) : Declaration :=
  ⟨op, "a-reatim.ads", op.line, 13, false⟩

/-- A reference retains the claim it was read under. Duplicates of
the same target/predicate are forbidden within that claim. -/
structure Edge where
  claim : Claim
  target : Operation
  role : Predicate
  deriving DecidableEq

def edge (o : Ordinal) (p : Predicate) (op : Operation) (role : Predicate) : Edge :=
  ⟨⟨.worker o.number, p⟩, op, role⟩

def requiredEdges (o : Ordinal) : List Edge :=
  operations.flatMap fun op =>
    [edge o .effects op .effects, edge o .aorte op .effects, edge o .aorte op .aorte]

def Edge.permitted (o : Ordinal) (e : Edge) : Bool :=
  decide (e.claim.owner = .worker o.number) &&
    (decide (e.claim.role = .aorte) || decide (e.role = .effects))

theorem allowed (o : Ordinal) (e : Edge) : e.permitted o = true ↔ e ∈ requiredEdges o := by
  rcases e with ⟨⟨owner, p⟩, op, role⟩
  cases p <;> cases role <;> cases op <;>
    simp [Edge.permitted, requiredEdges, edge, operations]

structure Records where
  ranges : List RangeRow
  declarations : List Declaration
  references : List Edge

/-- The timed caller determines the required cells.
Requiring a cell once and rejecting all other keys handles both
missing rows and substitutions with the same total count. -/
def table {α : Type} [DecidableEq α] (required actual : List α) : Bool :=
  decide actual.Nodup && actual.all (fun k => decide (k ∈ required)) &&
    required.all (fun k => decide (k ∈ actual))

theorem table_exact {α : Type} [DecidableEq α] {required actual : List α}
    (unique : required.Nodup) :
    table required actual = true ↔ actual.Perm required := by
  simp only [table, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨distinct, valid⟩, complete⟩
    exact (List.perm_ext_iff_of_nodup distinct unique).mpr (fun a => ⟨valid a, complete a⟩)
  · intro perm
    exact ⟨⟨perm.symm.nodup unique, fun _ => perm.mem_iff.mp⟩, fun _ => perm.mem_iff.mpr⟩

def Records.check (rs : Records) : Option Binding → Bool
  | none => rs.ranges.isEmpty && rs.declarations.isEmpty && rs.references.isEmpty
  | some t =>
    rs.ranges.all (RangeRow.valid t) &&
    table slots (rs.ranges.map (fun r => slot t.timing r.position)) &&
    table (operations.map declaration) rs.declarations &&
    rs.references.all (Edge.permitted t.owner) && table (requiredEdges t.owner) rs.references

structure Census (rs : Records) (t : Binding) : Prop where
  valid : ∀ row ∈ rs.ranges, row.valid t = true
  witnesses : (rs.ranges.map (fun row => slot t.timing row.position)).Perm slots
  external : rs.declarations.Perm (operations.map declaration)
  references : rs.references.Perm (requiredEdges t.owner)

theorem check_iff (rs : Records) (t : Binding) :
    rs.check (some t) = true ↔ Census rs t := by
  have decl : (operations.map declaration).Nodup := by decide
  have edges : (requiredEdges t.owner).Nodup := by cases t.owner <;> decide
  simp only [Records.check, Bool.and_eq_true, List.all_eq_true, allowed,
    table_exact slots_distinct, table_exact decl, table_exact edges]
  constructor
  · rintro ⟨⟨⟨⟨v, w⟩, d⟩, _⟩, r⟩
    exact ⟨v, w, d, r⟩
  · intro h
    exact ⟨⟨⟨⟨h.valid, h.witnesses⟩, h.external⟩, fun _ => h.references.mem_iff.mp⟩, h.references⟩

def Printed (rs : Records) : Option Binding → Prop
  | none => rs.ranges = [] ∧ rs.declarations = [] ∧ rs.references = []
  | some t => Census rs t

theorem accepts (rs : Records) (timing : Option Binding) :
    rs.check timing = true ↔ Printed rs timing := by
  cases timing with
  | none => simp [Records.check, Printed, and_assoc]
  | some t => exact check_iff rs t

private def position (t : Reader.Timing) : Nat → Nat
  | 1 => t.milliseconds
  | 2 => t.marginMinus
  | 3 => t.seconds
  | 4 => t.periodMinus
  | 5 => t.addition
  | _ => 0

theorem original_sites {rs : Records} {t : Binding} (h : Census rs t) :
    (rs.ranges.map RangeRow.position).Perm (positions t.timing) := by
  have inv : rs.ranges.map RangeRow.position =
      (rs.ranges.map (fun r => slot t.timing r.position)).map (position t.timing) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro row present
    have good : slot t.timing row.position ≠ 0 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (h.valid row present)).2
    simp only [Function.comp_apply]
    unfold slot at good ⊢
    repeat' first | split | solve | simp_all [position]
  rw [inv]
  exact h.witnesses.map (position t.timing)

theorem discharge {rs : Records} {t : Binding} (h : Census rs t) :
    rs.ranges.length = 5 ∧ rs.declarations.length = 5 ∧ rs.references.length = 15 := by
  exact ⟨by simpa [slots] using h.witnesses.length_eq, h.external.length_eq, by simpa [requiredEdges, operations] using h.references.length_eq⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Policy.Timed
