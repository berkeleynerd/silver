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

def inScope (owns : Bool) (actions : Nat) (d : Diagnostic) : Bool :=
  match d.owner with
  | .action i => owns && decide (0 < i ∧ i ≤ actions)
  | _ => false

def clean (flow : List Diagnostic) (i : Nat) :=
  flow.all fun d => decide (d.owner ≠ .action i)

def warned (flow : List Diagnostic) (i : Nat) := !clean flow i

theorem warned_iff {flow i} :
    warned flow i = true ↔ ∃ d ∈ flow, d.owner = .action i := by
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

/-- References have passed the raw policy's entity and predicate decoding.
In particular postconditions are rejected for tasks. The first member test,
per-target token insertion and final predicate sets are independent of the
individual permissions, just as in List_OK and Assumption_Sets_OK. -/
structure ReferenceChecks (owns : Bool) (ws : List Reader.Worker) (e : Entry) : Prop where
  present : ∀ i, e.claim.owner = .worker i → e.premises ≠ []
  unique : e.premises.Nodup
  permitted : ∀ c ∈ e.premises, direct owns ws e.claim.owner c.owner = true ∧
    (e.claim.role = .effects → c.role = .effects)
  complete : ∀ c ∈ e.premises,
    (⟨c.owner, .effects⟩ : Claim) ∈ e.premises ∧
    ((⟨c.owner, .aorte⟩ : Claim) ∈ e.premises ↔ e.claim.role = .aorte)

def references (owns : Bool) (ws : List Reader.Worker) (e : Entry) : Bool :=
  decide (ReferenceChecks owns ws e)

private theorem no_edges {owns ws owner p deps}
    (other : ∀ i, owner ≠ .worker i) (denied : ∀ target, direct owns ws owner target = false) :
    ReferenceChecks owns ws ⟨⟨owner, p⟩, deps⟩ ↔ deps = [] := by
  constructor
  · intro checked
    exact List.eq_nil_iff_forall_not_mem.mpr fun c h =>
      Bool.false_ne_true ((denied c.owner).symm.trans (checked.permitted c h).1)
  · rintro rfl
    refine ⟨?_, List.nodup_nil, by simp, by simp⟩
    intro i h
    exact False.elim (other i h)

private theorem worker_edges {ws : List Reader.Worker} {i : Nat} (positive : 0 < i)
    (bounded : i - 1 < ws.length) (p : Predicate) (deps : List Claim) :
    ReferenceChecks true ws ⟨⟨.worker i, p⟩, deps⟩ ↔
      deps.Perm (assumptions ws ⟨.worker i, p⟩) := by
  let target := Owner.action ws[i - 1].target
  have exact_target (o : Owner) : direct true ws (.worker i) o = true ↔ o = target := by
    cases o <;> simp [direct, positive, List.getElem?_eq_getElem bounded, target, eq_comm]
  have model (c : Claim) : c ∈ assumptions ws ⟨.worker i, p⟩ ↔
      c.owner = target ∧ (c.role = .effects ∨ p = .aorte) := by
    rcases c with ⟨owner, role⟩
    cases p <;> cases role <;>
      simp [assumptions, List.getElem?_eq_getElem bounded, target]
  have unique : (assumptions ws ⟨.worker i, p⟩).Nodup := by
    cases p <;> simp [assumptions, List.getElem?_eq_getElem bounded]
  constructor
  · intro checked
    apply (List.perm_ext_iff_of_nodup checked.unique unique).mpr
    intro c
    rw [model]
    constructor
    · intro member
      have policy := checked.permitted c member
      exact ⟨(exact_target c.owner).mp policy.1, by
        have permitted : p = .effects → c.role = .effects := policy.2
        cases p with
        | effects => exact .inl (permitted rfl)
        | aorte => exact .inr rfl⟩
    · obtain ⟨d, member⟩ := List.exists_mem_of_ne_nil deps (checked.present i rfl)
      have same := (exact_target d.owner).mp (checked.permitted d member).1
      have hits : (⟨d.owner, .effects⟩ : Claim) ∈ deps ∧
          ((⟨d.owner, .aorte⟩ : Claim) ∈ deps ↔ p = .aorte) := checked.complete d member
      rw [same] at hits
      rcases c with ⟨owner, role⟩
      change owner = target ∧ (role = .effects ∨ p = .aorte) → _
      rintro ⟨rfl, selected⟩
      cases role with
      | effects => exact hits.1
      | aorte => exact hits.2.mpr (selected.resolve_left (by decide))
  · intro edges
    have membership (c : Claim) := (edges.mem_iff.trans (model c))
    refine ⟨?_, edges.nodup_iff.mpr unique, ?_, ?_⟩
    · intro _ _
      exact List.ne_nil_of_mem ((membership ⟨target, .effects⟩).mpr ⟨rfl, .inl rfl⟩)
    · intro c member
      have h := (membership c).mp member
      exact ⟨(exact_target c.owner).mpr h.1, fun isEffects =>
        h.2.resolve_right (by change p = .effects at isEffects; simp [isEffects])⟩
    · intro c member
      have same := ((membership c).mp member).1
      change (⟨c.owner, .effects⟩ : Claim) ∈ deps ∧
        ((⟨c.owner, .aorte⟩ : Claim) ∈ deps ↔ p = .aorte)
      simp only [membership, same, true_or, true_and, reduceCtorEq, false_or]

theorem references_iff {owns actions ws warning} {e : Entry}
    (active : required owns actions (List.length ws) warning e.claim = true) :
    references owns ws e = true ↔ e.premises.Perm (assumptions ws e.claim) := by
  rw [references, decide_eq_true_eq]
  rcases e with ⟨⟨owner, role⟩, deps⟩
  cases owner
  case worker i =>
    simp only [required, Bool.and_eq_true, decide_eq_true_eq] at active
    obtain ⟨rfl, lo, hi⟩ := active
    exact worker_edges lo (by omega) role deps
  all_goals
    rw [no_edges (by simp) (by intro target; rfl)]
    simp [assumptions]

/-- The native array contains seven owners, each with two predicate
columns. The first action always exists, and the second task can share
its target. Only a second action requires a second Effects scan. -/
def cells : List Claim :=
  ([.other, .unit, .singleton, .action 1, .action 2, .worker 1, .worker 2] : List Owner).flatMap
    fun owner => [⟨owner, .effects⟩, ⟨owner, .aorte⟩]

inductive Demand
  | never | main | packageUnit | firstClean | secondClean | secondAction | secondWorker

def demand : Claim → Demand
  | ⟨.unit, .effects⟩ => .main
  | ⟨.unit, .aorte⟩ | ⟨.singleton, .aorte⟩ | ⟨.action 1, .aorte⟩ | ⟨.worker 1, _⟩ => .packageUnit
  | ⟨.action 1, .effects⟩ => .firstClean
  | ⟨.action 2, .effects⟩ => .secondClean
  | ⟨.action 2, .aorte⟩ => .secondAction
  | ⟨.worker 2, _⟩ => .secondWorker
  | _ => .never

def Demand.test (owns : Bool) (actions n : Nat) (flow : List Diagnostic) : Demand → Bool
  | .never => false
  | .main => !owns
  | .packageUnit => owns
  | .firstClean => owns && clean flow 1
  | .secondClean => owns && decide (actions = 2) && clean flow 2
  | .secondAction => owns && decide (actions = 2)
  | .secondWorker => owns && decide (n = 2)

def cellValue (owns : Bool) (actions n : Nat) (flow : List Diagnostic) (c : Claim) :=
  (demand c).test owns actions n flow

def Counts (actions n : Nat) := 1 ≤ actions ∧ actions ≤ n ∧ n ≤ 2

theorem cell_value {actions n} (domain : Counts actions n) (owns : Bool) (flow : List Diagnostic)
    (c : Claim) : cellValue owns actions n flow c =
      required owns actions n (warned flow) c := by
  obtain ⟨lo, mid, hi⟩ := domain
  have lo' : 1 ≤ n := by omega
  have two : 2 ≤ actions ↔ actions = 2 := by omega
  have second : 2 ≤ n ↔ n = 2 := by omega
  rcases c with ⟨owner, role⟩
  cases owner with
  | action i | worker i =>
    match i with
    | 0 | 1 | 2 =>
      cases role <;> simp [cellValue, demand, Demand.test, required, warned, lo, lo', two, second, Bool.and_assoc]
    | k + 3 =>
      have a : ¬ k + 3 ≤ actions := by omega
      have w : ¬ k + 3 ≤ n := by omega
      cases role <;> simp [cellValue, demand, Demand.test, required, a, w]
  | _ => cases role <;> rfl

theorem selected_cell {actions n owns flow c} (domain : Counts actions n)
    (enabled : required owns actions n (warned flow) c = true) : c ∈ cells := by
  obtain ⟨lo, mid, hi⟩ := domain
  rcases c with ⟨owner, role⟩
  cases owner with
  | action i | worker i =>
    simp only [required, Bool.and_eq_true, decide_eq_true_eq] at enabled
    have ix : i = 1 ∨ i = 2 := by omega
    rcases ix with rfl | rfl <;> cases role <;> decide
  | _ => cases role <;> decide

/-- An unresolved ordinal cannot silently disappear in the projection
to the two physical action and worker slots. -/
def completeTable (owns : Bool) (actions n : Nat) (flow : List Diagnostic) (seen : List Claim) :=
  seen.all (fun c => decide (c ∈ cells)) &&
    cells.all (fun c => decide (c ∈ seen) == cellValue owns actions n flow c)

theorem complete_iff {actions n owns flow seen} (domain : Counts actions n) :
    completeTable owns actions n flow seen = true ↔
      ∀ c, c ∈ seen ↔ required owns actions n (warned flow) c = true := by
  simp only [completeTable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, cell_value domain]
  constructor
  · rintro ⟨inside, same⟩ c
    constructor
    · intro hit
      rw [← same c (inside c hit), decide_eq_true_eq]
      exact hit
    · intro enabled
      exact of_decide_eq_true ((same c (selected_cell domain enabled)).trans enabled)
  · intro ok
    refine ⟨fun c hit => selected_cell domain ((ok c).mp hit), fun c _ => ?_⟩
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, ok])

def dependencies (owns : Bool) (ws : List Reader.Worker) (actions : Nat)
    (flow : List Diagnostic) (es : List Entry) : Bool :=
  match scan es [] with
  | none => false
  | some seen =>
    completeTable owns actions ws.length flow seen &&
      es.all (references owns ws)

theorem dependencies_iff {owns ws actions flow es} (domain : Counts actions (List.length ws)) :
    dependencies owns ws actions flow es = true ↔
      Accepted owns ws actions (warned flow) es := by
  constructor
  · intro ok
    unfold dependencies at ok
    cases h : scan es [] with
    | none => simp [h] at ok
    | some seen =>
      obtain rfl := result_eq h
      simp only [h, Bool.and_eq_true, complete_iff domain, List.mem_append, List.not_mem_nil,
        or_false, List.mem_reverse] at ok
      refine ⟨((scanned es []).mp h).1, ok.1, ?_⟩
      intro e mem
      exact (references_iff ((ok.1 e.claim).mp (List.mem_map.mpr ⟨e, mem, rfl⟩))).mp
        (List.all_eq_true.mp ok.2 e mem)
  · intro valid
    have ran := (scanned es []).mpr ⟨valid.fresh, by simp⟩
    rw [dependencies, ran]
    refine Bool.and_eq_true_iff.mpr ⟨(complete_iff domain).mpr ?_, List.all_eq_true.mpr ?_⟩
    · simpa using valid.seen
    · intro e member
      exact (references_iff ((valid.seen e.claim).mp (List.mem_map.mpr ⟨e, member, rfl⟩))).mpr
        (valid.edges e member)

end Silver.Packages.ProtectedObjects.StaticTasks.Policy
