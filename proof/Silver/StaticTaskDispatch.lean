module

public import Silver.StaticTaskReferences

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Policy
open Classical

/-! The string policy on decoded task records. The common reader has
already delimited the arrays, resolved the entity keys and audited the
diagnostic rows. SPARK relates this policy to the raw and executable
paths. Each task decision below is used in the complete source join. -/

namespace Dispatch

/-- Typed selectors prevent a witness from reading a flow array, or
a warning scan from using an unrelated list of diagnostic owners. -/
inductive Field | flow | proof | assumptions

def Field.value : Field → Type
  | .flow => List Diagnostic
  | .proof => List Row
  | .assumptions => List Entry

def diagnosticField := Field.flow
def workerField := Field.proof
def claimField := Field.assumptions

inductive Entity | main | protectedObject | procedureOne | procedureTwo | workerOne | workerTwo | unknown

def Entity.ofOwner : Owner → Entity
  | .unit => .main
  | .singleton => .protectedObject
  | .action 1 => .procedureOne
  | .action 2 => .procedureTwo
  | .worker 1 => .workerOne
  | .worker 2 => .workerTwo
  | _ => .unknown

def Entity.owner : Entity → Owner
  | .main => .unit
  | .protectedObject => .singleton
  | .procedureOne => .action 1
  | .procedureTwo => .action 2
  | .workerOne => .worker 1
  | .workerTwo => .worker 2
  | .unknown => .other

def classify (c : Claim) : Claim := ⟨(Entity.ofOwner c.owner).owner, c.role⟩

def allowed (c : Claim) : Bool := decodedClaim (classify c)

theorem classified {c : Claim} (ok : allowed c = true) : classify c = c := by
  rw [allowed, decodedClaim_eq, decide_eq_true_eq] at ok
  rcases c with ⟨owner, role⟩
  cases owner with
  | action i | worker i =>
    match i with
    | 1 | 2 => rfl
    | 0 | _ + 3 => exact False.elim (ok rfl)
  | _ => rfl

theorem active_allowed {actions n owns flow c} (domain : Counts actions n)
    (enabled : required owns actions n (warned flow) c = true) :
    allowed c = true := by
  rw [allowed, decodedClaim_eq, decide_eq_true_eq]
  rcases c with ⟨owner, role⟩
  cases owner with
  | other => cases role <;> simp [required] at enabled
  | action i | worker i =>
    simp only [required, Bool.and_eq_true, decide_eq_true_eq] at enabled
    obtain ⟨lower, upper, hi⟩ := domain
    have ix : i = 1 ∨ i = 2 := by omega
    rcases ix with rfl | rfl <;> intro h <;> cases h
  | _ => intro h; cases h

inductive CleanKind | first | second

structure CleanScans where
  firstSlot : Nat
  secondSlot : Nat
  firstCall : CleanKind
  secondCall : CleanKind

def scans : CleanScans := ⟨1, 2, .first, .second⟩

def CleanScans.slot (s : CleanScans) : CleanKind → Nat
  | .first => s.firstSlot
  | .second => s.secondSlot

def CleanScans.test (s : CleanScans) (owns : Bool) (actions n : Nat) (flow : List Diagnostic) :
    Demand → Bool
  | .firstClean => decide (n ≠ 0) && owns && clean flow (s.slot s.firstCall)
  | .secondClean => decide (n ≠ 0) && owns && decide (actions = 2) && clean flow (s.slot s.secondCall)
  | d => d.test owns actions n flow

/-- One advisory on the first action must not drop the second action's
Effects cell. This distinguishes the two orders even at equal counts. -/
theorem separate_actions :
    scans.test true 2 2 [⟨.action 1⟩] .firstClean = false ∧
    scans.test true 2 2 [⟨.action 1⟩] .secondClean = true ∧
    scans.test true 2 2 [⟨.action 2⟩] .firstClean = true ∧
    scans.test true 2 2 [⟨.action 2⟩] .secondClean = false := by decide

def finish (owns : Bool) (actions n : Nat) (flow : List Diagnostic) (seen : List Claim) :=
  seen.all (fun c => decide (c ∈ cells)) &&
    cells.all (fun c => decide (c ∈ seen) == scans.test owns actions n flow (demand c))

theorem finish_eq {actions n} (domain : Counts actions n) (owns : Bool)
    (flow : List Diagnostic) (seen : List Claim) :
    finish owns actions n flow seen = completeTable owns actions n flow seen := by
  have positive : n ≠ 0 := by obtain ⟨l, m, _⟩ := domain; omega
  have eq (d : Demand) : scans.test owns actions n flow d = d.test owns actions n flow := by
    cases d <;> simp [CleanScans.test, positive, scans, CleanScans.slot, Demand.test]
  simp only [finish, completeTable, cellValue, eq]

/-- Dependencies_From at the next decoded array element. Fresh and Add
use the same decoded claim. The task branch has a nonempty worker list.
No assumptions are processed after an invalid claim or repeated cell. -/
def visit (owns : Bool) (ws : List Reader.Worker) (actions : Nat) (flow : List Diagnostic) :
    List Entry → List Claim → Bool
  | [], seen => finish owns actions ws.length flow seen
  | e :: es, seen =>
    allowed e.claim && !decide (classify e.claim ∈ seen) && decodedReferences owns ws e &&
      visit owns ws actions flow es (classify e.claim :: seen)

theorem visited {ws : List Reader.Worker} {actions} (domain : Counts actions ws.length)
    (owns : Bool) (flow : List Diagnostic) (es : List Entry) (seen : List Claim) :
    visit owns ws actions flow es seen =
      (es.all (fun e => allowed e.claim) &&
       match scan es seen with
       | none => false
       | some last => completeTable owns actions ws.length flow last &&
           es.all (references owns ws)) := by
  induction es generalizing seen with
  | nil => simp [visit, scan, finish_eq domain]
  | cons e es ih =>
    cases ok : allowed e.claim with
    | false => simp [visit, ok]
    | true =>
      rw [visit, classified ok, decodedReferences_eq, ih, scan]
      by_cases old : e.claim ∈ seen
      · simp [old]
      · simp only [old, ↓reduceIte, ok, List.all_cons, decide_false, Bool.not_false,
          Bool.true_and, Bool.and_true]
        cases scan es (e.claim :: seen) <;>
          simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem visit_iff {ws : List Reader.Worker} {actions owns flow es}
    (domain : Counts actions ws.length) :
    visit owns ws actions flow es [] = true ↔ Accepted owns ws actions (warned flow) es := by
  rw [visited domain, Bool.and_eq_true]
  change _ ∧ dependencies owns ws actions flow es = true ↔ _
  rw [dependencies_iff domain]
  exact ⟨And.right, fun h => ⟨List.all_eq_true.mpr (fun e member =>
    active_allowed domain ((h.seen e.claim).mp (List.mem_map.mpr ⟨e, member, rfl⟩))), h⟩⟩

end Dispatch
end Silver.Packages.ProtectedObjects.StaticTasks.Policy
