module

public import Silver.StaticTaskPolicy

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Policy
open Classical

/-- A normalized flow row has already passed the native source-site and
advisory checks. Only an action can own such an advisory. The two clean
action scans use the same list, including when both workers share a target. -/
structure Diagnostic where
  owner : Owner
  warning : Bool

def clean (flow : List Diagnostic) (i : Nat) :=
  flow.all fun d => !(d.warning && decide (d.owner = .action i))

def warned (flow : List Diagnostic) (i : Nat) := !clean flow i

theorem warned_iff {flow i} :
    warned flow i = true ↔ ∃ d ∈ flow, d.warning = true ∧ d.owner = .action i := by
  simp [warned, clean]

/-- The membership list represents the true cells of the Seen array.
The native loop checks Fresh before Add, so a duplicate cannot be
hidden by comparing only the final set of claims. -/
def scan : List Entry → List Claim → Option (List Claim)
  | [], seen => some seen
  | e :: es, seen =>
    if e.claim ∈ seen then none else scan es (e.claim :: seen)

private theorem scanned (es : List Entry) (seen : List Claim) :
    scan es seen = some ((es.map Entry.claim).reverse ++ seen) ↔
      (es.map Entry.claim).Nodup ∧ ∀ c ∈ es.map Entry.claim, c ∉ seen := by
  induction es generalizing seen with
  | nil => simp [scan]
  | cons e es ih =>
    by_cases old : e.claim ∈ seen
    · simp [scan, old]
    · simp only [scan, old, ↓reduceIte, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, ih, List.nodup_cons, List.mem_cons]
      grind

private theorem result_eq {es : List Entry} {seen actual : List Claim}
    (h : scan es seen = some actual) : actual = (es.map Entry.claim).reverse ++ seen := by
  induction es generalizing seen with
  | nil => simpa [scan] using h.symm
  | cons e es ih =>
    rw [scan] at h
    split at h
    · contradiction
    · simpa using ih h

def references (owns : Bool) (ws : List Reader.Worker) (e : Entry) : Bool :=
  e.premises.all (fun c => direct owns ws e.claim.owner c.owner) &&
    decide (e.premises.Perm (assumptions ws e.claim))

private theorem directed {owns actions ws warning} {e : Entry}
    (active : required owns actions (List.length ws) warning e.claim = true)
    (edges : e.premises.Perm (assumptions ws e.claim)) :
    references owns ws e = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, decide_eq_true edges⟩
  intro c present
  have ref := edges.mem_iff.mp present
  rcases e with ⟨⟨owner, role⟩, deps⟩
  cases owner <;> try simp [assumptions] at ref
  rename_i i
  simp only [required, Bool.and_eq_true, decide_eq_true_eq] at active
  obtain ⟨rfl, lo, hi⟩ := active
  have ordinal : i - 1 < ws.length := by omega
  cases role <;>
    simp [List.getElem?_eq_getElem ordinal] at ref <;>
    rcases ref with rfl | rfl <;>
    simp [direct, lo, List.getElem?_eq_getElem ordinal]

def dependencies (owns : Bool) (ws : List Reader.Worker) (actions : Nat)
    (flow : List Diagnostic) (es : List Entry) : Bool :=
  match scan es [] with
  | none => false
  | some seen =>
    decide (∀ c, c ∈ seen ↔ required owns actions ws.length (warned flow) c = true) &&
      es.all (references owns ws)

theorem dependencies_iff {owns ws actions flow es} :
    dependencies owns ws actions flow es = true ↔
      Accepted owns ws actions (warned flow) es := by
  constructor
  · intro ok
    unfold dependencies at ok
    cases h : scan es [] with
    | none => simp [h] at ok
    | some seen =>
      obtain rfl := result_eq h
      simp only [h, Bool.and_eq_true, decide_eq_true_eq, List.mem_append, List.not_mem_nil,
        or_false, List.mem_reverse] at ok
      refine ⟨((scanned es []).mp h).1, ok.1, ?_⟩
      intro e mem
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 e mem)).2
  · intro valid
    have ran := (scanned es []).mpr ⟨valid.fresh, by simp⟩
    rw [dependencies, ran]
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, List.all_eq_true.mpr ?_⟩
    · simpa using valid.seen
    · intro e member
      exact directed ((valid.seen e.claim).mp (List.mem_map.mpr ⟨e, member, rfl⟩))
        (valid.edges e member)

end Silver.Packages.ProtectedObjects.StaticTasks.Policy
