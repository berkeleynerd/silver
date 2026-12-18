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

def active : Bool → List Reader.Worker → Option Reader.Timing
  | true, [w] => if w.timing.periodMS = 0 then none else some w.timing
  | _, _ => none

/-- Time_Slot, with the two declaration slots reserved. Invalid or
ambiguous offsets cannot supply all five witnesses. -/
def slot (t : Reader.Timing) (pos : Nat) : Nat :=
  if pos = 0 then 0
  else if pos = t.milliseconds then 3
  else if pos = t.marginMinus then 4
  else if pos = t.seconds then 5
  else if pos = t.periodMinus then 6
  else if pos = t.addition then 7
  else 0

def positions (t : Reader.Timing) :=
  [t.milliseconds, t.marginMinus, t.seconds, t.periodMinus, t.addition]

def slots := [3, 4, 5, 6, 7]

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

def RangeRow.valid (t : Reader.Timing) (r : RangeRow) : Bool :=
  decide (r.owner = 1) && r.atBody && r.checkAtBody && decide (r.checkPosition = r.position) &&
    r.proved && r.unsuppressed && r.exactMessage && r.originalStatus && decide (slot t r.position ≠ 0)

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

def edge (p : Predicate) (op : Operation) (role : Predicate) : Edge :=
  ⟨⟨.worker 1, p⟩, op, role⟩

def requiredEdges : List Edge :=
  operations.flatMap fun op =>
    [edge .effects op .effects, edge .aorte op .effects, edge .aorte op .aorte]

def Edge.permitted (e : Edge) : Bool :=
  decide (e.claim.owner = .worker 1) &&
    (decide (e.claim.role = .aorte) || decide (e.role = .effects))

theorem allowed (e : Edge) : e.permitted = true ↔ e ∈ requiredEdges := by
  rcases e with ⟨⟨owner, p⟩, op, role⟩
  cases p <;> cases role <;> cases op <;>
    simp [Edge.permitted, requiredEdges, edge, operations]

structure Records where
  ranges : List RangeRow
  declarations : List Declaration
  references : List Edge

/-- The set of required cells is fixed by the single-worker route.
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

def Records.check (rs : Records) : Option Reader.Timing → Bool
  | none => rs.ranges.isEmpty && rs.declarations.isEmpty && rs.references.isEmpty
  | some t =>
    rs.ranges.all (RangeRow.valid t) &&
    table slots (rs.ranges.map (fun r => slot t r.position)) &&
    table (operations.map declaration) rs.declarations &&
    rs.references.all Edge.permitted && table requiredEdges rs.references

structure Census (rs : Records) (t : Reader.Timing) : Prop where
  valid : ∀ row ∈ rs.ranges, row.valid t = true
  witnesses : (rs.ranges.map (fun row => slot t row.position)).Perm slots
  external : rs.declarations.Perm (operations.map declaration)
  references : rs.references.Perm requiredEdges

theorem check_iff (rs : Records) (t : Reader.Timing) :
    rs.check (some t) = true ↔ Census rs t := by
  have decl : (operations.map declaration).Nodup := by decide
  have edges : requiredEdges.Nodup := by decide
  simp only [Records.check, Bool.and_eq_true, List.all_eq_true, allowed,
    table_exact slots_distinct, table_exact decl, table_exact edges]
  constructor
  · rintro ⟨⟨⟨⟨v, w⟩, d⟩, _⟩, r⟩
    exact ⟨v, w, d, r⟩
  · intro h
    exact ⟨⟨⟨⟨h.valid, h.witnesses⟩, h.external⟩, fun _ => h.references.mem_iff.mp⟩, h.references⟩

def Printed (rs : Records) : Option Reader.Timing → Prop
  | none => rs.ranges = [] ∧ rs.declarations = [] ∧ rs.references = []
  | some t => Census rs t

theorem accepts (rs : Records) (timing : Option Reader.Timing) :
    rs.check timing = true ↔ Printed rs timing := by
  cases timing with
  | none => simp [Records.check, Printed, and_assoc]
  | some t => exact check_iff rs t

private def position (t : Reader.Timing) : Nat → Nat
  | 3 => t.milliseconds
  | 4 => t.marginMinus
  | 5 => t.seconds
  | 6 => t.periodMinus
  | 7 => t.addition
  | _ => 0

theorem original_sites {rs : Records} {t : Reader.Timing} (h : Census rs t) :
    (rs.ranges.map RangeRow.position).Perm (positions t) := by
  have inv : rs.ranges.map RangeRow.position =
      (rs.ranges.map (fun r => slot t r.position)).map (position t) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro row present
    have good : slot t row.position ≠ 0 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (h.valid row present)).2
    simp only [Function.comp_apply]
    unfold slot at good ⊢
    repeat' first | split | solve | simp_all [position]
  rw [inv]
  exact h.witnesses.map (position t)

theorem discharge {rs : Records} {t : Reader.Timing} (h : Census rs t) :
    rs.ranges.length = 5 ∧ rs.declarations.length = 5 ∧ rs.references.length = 15 := by
  exact ⟨by simpa [slots] using h.witnesses.length_eq, h.external.length_eq, h.references.length_eq⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Policy.Timed
