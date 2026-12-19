module

public import Silver.ScalarWorkerPolicySites
public import Silver.StaticTaskReferences

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report

open StaticTasks.Policy

/-- The shared Claim type uses the declaration ordinal for subprograms.
Ordinal four denotes the sole ordinary function, outside the singleton. -/
def helper : Owner := .action recipe.helper
def publisher : Owner := .action recipe.publish
def taker : Owner := .action recipe.take
def task (first : Bool) : Owner := .worker (if first then 1 else 2)

def calls (computing : Bool) : List Owner :=
  if computing then [taker, helper, publisher] else [.action 1]

def targets (owns first : Bool) : Owner → List Owner
  | .worker 1 => if owns then calls first else []
  | .worker 2 => if owns then calls (!first) else []
  | _ => []

def directTarget (s : Source) (owns : Bool) (caller callee : Owner) : Bool :=
  let w := s.task (decide (caller = .worker 1))
  owns && decide (caller = .worker 1 ∨ caller = .worker 2) &&
    (if callee = publisher ∨ callee = helper then decide (w.target = recipe.take)
     else decide (callee = .action 1 ∨ callee = taker) &&
       decide (w.target = if callee = .action 1 then 1 else 2))

theorem direct_iff (s : Source) (ok : recipe.accepts s = true) (owns : Bool)
    (caller callee : Owner) :
    directTarget s owns caller callee = true ↔ callee ∈ targets owns s.workerFirst caller := by
  by_cases worker : caller = .worker 1 ∨ caller = .worker 2
  · rcases worker with rfl | rfl <;>
      simp only [directTarget, role_order s ok, targets] <;>
      cases owns <;> cases s.workerFirst <;>
      simp [calls, helper, publisher, taker, recipe] <;> grind
  · have none : targets owns s.workerFirst caller = [] := by
      cases caller with
      | worker i =>
        match i with
        | 0 | _ + 3 => rfl
        | 1 | 2 => simp at worker
      | _ => rfl
    simp [directTarget, worker, none]

inductive Cell
  | base (demand : Demand)
  | thirdClean
  | scalarUnit
  | worker (first : Bool) (demand : Demand)

def cell : Claim → Cell
  | ⟨.action 3, .effects⟩ => .thirdClean
  | ⟨.action 3, .aorte⟩ | ⟨.action 4, .aorte⟩ => .scalarUnit
  | ⟨.worker 1, .effects⟩ => .worker true .packageUnit
  | ⟨.worker 2, .effects⟩ => .worker false .secondWorker
  | c => .base (demand c)

def Cell.test (owns : Bool) (actions n : Nat) (first : Bool) (flow : List Diagnostic) : Cell → Bool
  | .base .secondAction => owns && decide (actions ≥ 2)
  | .base d => d.test owns actions n flow
  | .thirdClean => owns && hasScalar n actions && clean flow recipe.publish
  | .scalarUnit => owns && hasScalar n actions
  | .worker which d => d.test owns actions n flow && !(hasScalar n actions && (which == first))

theorem ordinary_cell {actions n} (domain : Counts actions n) (owns first : Bool)
    (flow : List Diagnostic) (c : Claim) :
    (cell c).test owns actions n first flow = required owns actions n (warned flow) c := by
  rw [← cell_value domain]
  obtain ⟨_, _, _⟩ := domain
  have ordinary : hasScalar n actions = false := by
    simp [hasScalar, recipe, show actions ≠ 3 by omega]
  have two : actions ≥ 2 ↔ actions = 2 := by omega
  rcases c with ⟨o, p⟩
  cases o with
  | worker i | action i =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
      cases p <;> simp [cell, Cell.test, cellValue, demand, Demand.test, two, ordinary]
  | _ => cases p <;> rfl

def requiredClaims (owns first : Bool) (flow : List Diagnostic) : List Claim :=
  if owns then
    [⟨.unit, .aorte⟩, ⟨.singleton, .aorte⟩, ⟨.action 1, .aorte⟩, ⟨taker, .aorte⟩,
     ⟨publisher, .aorte⟩, ⟨helper, .aorte⟩, ⟨.worker 1, .aorte⟩, ⟨.worker 2, .aorte⟩,
     ⟨task (!first), .effects⟩] ++
    (if clean flow 1 then [⟨.action 1, .effects⟩] else []) ++
    (if clean flow 3 then [⟨publisher, .effects⟩] else [])
  else [⟨.unit, .effects⟩]

def owners : List Owner :=
  [.other, .unit, .singleton, .action 1, taker, publisher, helper, .worker 1, .worker 2]

def table : List Claim := owners.flatMap fun owner => [⟨owner, .effects⟩, ⟨owner, .aorte⟩]

set_option maxHeartbeats 1000000 in
theorem scalar_cell (owns first : Bool) (flow : List Diagnostic) (c : Claim) :
    (cell c).test owns 3 2 first flow = true ↔ c ∈ requiredClaims owns first flow := by
  have mem (x : Claim) (b : Bool) :
      c ∈ (if b then [x] else []) ↔ b = true ∧ c = x := by cases b <;> simp
  rw [requiredClaims]
  by_cases yes : owns = true
  · rw [ite_eq_left yes, List.mem_append, List.mem_append, mem, mem]
    rcases c with ⟨o, p⟩
    cases o with
    | worker i | action i =>
      match i with
      | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
        cases p <;> cases first <;>
          simp [cell, Cell.test, demand, Demand.test, hasScalar, yes, taker, helper,
            publisher, task, recipe]
    | _ =>
      cases p <;> cases first <;>
        simp [cell, Cell.test, demand, Demand.test, yes, taker, helper, publisher, task]
  · rw [ite_eq_right yes]
    rcases c with ⟨o, p⟩
    cases o with
    | worker i | action i =>
      match i with
      | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
        cases p <;> simp [cell, Cell.test, demand, Demand.test, yes]
    | _ => cases p <;> simp [cell, Cell.test, demand, Demand.test, yes]

theorem inventory (owns first : Bool) (flow : List Diagnostic) :
    (requiredClaims owns first flow).Nodup ∧ requiredClaims owns first flow ⊆ table := by
  unfold requiredClaims
  cases owns <;> cases first <;> cases clean flow 1 <;> cases clean flow 3 <;> decide

/-- The universal Direct_Target test is independent of the per-target
predicate test. A whole missing pair would pass the latter on an empty row. -/
def premises (owns first : Bool) (c : Claim) : List Claim :=
  (targets owns first c.owner).flatMap fun o =>
    [⟨o, .effects⟩] ++ (if c.role = .aorte then [⟨o, .aorte⟩] else [])

private theorem premises_mem (owns first : Bool) (c d : Claim) :
    d ∈ premises owns first c ↔ d.owner ∈ targets owns first c.owner ∧
      (d.role = .effects ∨ c.role = .aorte) := by
  rcases d with ⟨o, p⟩
  rcases c with ⟨caller, role⟩
  cases role <;> cases p <;> simp [premises]

private theorem unique (owns first : Bool) (c : Claim) :
    (premises owns first c).Nodup := by
  rcases c with ⟨o, role⟩
  cases o with
  | worker i =>
    match i with
    | 0 | _ + 3 => exact List.nodup_nil
    | 1 | 2 => cases owns <;> cases first <;> cases role <;> decide
  | _ => exact List.nodup_nil

def permitted (owns first : Bool) (c d : Claim) :=
  Reference.program.policy (Reference.program.scope c.role) d.owner (some (Reference.atom d.role))
    (decide (d.owner ∈ targets owns first c.owner))

theorem permitted_iff (owns first : Bool) (c d : Claim) :
    permitted owns first c d = true ↔ d.owner ∈ targets owns first c.owner ∧
      (d.role = .effects ∨ c.role = .aorte) := by
  rcases c with ⟨_, role⟩
  rcases d with ⟨_, p⟩
  cases role <;> cases p <;>
    simp [permitted, Reference.Program.policy, Reference.Program.scope,
      Reference.program, Reference.atom]

def references (owns first : Bool) (e : Entry) : Bool :=
  Reference.workerPresent e &&
  Reference.program.setsFrom (Reference.program.scope e.claim.role) (fun _ => false) e.premises [] &&
  e.premises.all (permitted owns first e.claim) &&
  (targets owns first e.claim.owner).all fun o => decide ((⟨o, .effects⟩ : Claim) ∈ e.premises)

theorem references_iff (owns first : Bool) (flow : List Diagnostic) (e : Entry)
    (required : e.claim ∈ requiredClaims owns first flow) :
    references owns first e = true ↔ e.premises.Perm (premises owns first e.claim) := by
  have sets := Reference.setsFrom_iff (Reference.program.scope e.claim.role) (fun _ => false)
    e.premises []
  have clear : ∀ c ∈ e.premises, c ∉ ([] : List Claim) := by simp
  rw [List.map_nil, List.append_nil, and_iff_right clear,
    Reference.final_sets _ _ _ (fun _ _ => rfl)] at sets
  simp only [references, Bool.and_eq_true, Reference.workerPresent_iff, sets, List.all_eq_true,
    permitted_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨_, fresh, full⟩, allowed⟩, allTargets⟩
    apply (List.perm_ext_iff_of_nodup fresh (unique owns first e.claim)).mpr
    intro d
    rw [premises_mem]
    constructor
    · exact allowed d
    · rcases d with ⟨target, role⟩
      rintro ⟨hit, which⟩
      have effects := allTargets target hit
      cases role with
      | effects => exact effects
      | aorte => exact (full _ effects).2.mpr (which.resolve_left (by simp))
  · intro perm
    have mem (c : Claim) := perm.mem_iff.trans (premises_mem owns first e.claim c)
    refine ⟨⟨⟨?_, perm.nodup_iff.mpr (unique owns first e.claim), ?_⟩,
      fun c h => (mem c).mp h⟩, fun o h => (mem ⟨o, .effects⟩).mpr ⟨h, .inl rfl⟩⟩
    · intro i owner
      have claim := (scalar_cell owns first flow e.claim).mpr required
      have valid : owns = true ∧ (i = 1 ∨ i = 2) := by
        rcases e with ⟨⟨o,p⟩, _⟩
        change o = .worker i at owner
        subst o
        match i with
        | 0 | 1 | 2 | _ + 3 =>
          cases p <;> simp [cell, Cell.test, demand, Demand.test] at claim <;> simp [claim]
      obtain ⟨rfl, ix⟩ := valid
      have hit : ∃ o, o ∈ targets true first e.claim.owner := by
        rw [owner]
        rcases ix with rfl | rfl <;> cases first <;> simp [targets, calls]
      obtain ⟨o, h⟩ := hit
      exact List.ne_nil_of_mem ((mem ⟨o, .effects⟩).mpr ⟨h, .inl rfl⟩)
    · intro d hit
      have member := ((mem d).mp hit).1
      simp only [mem, member, true_and, true_or, reduceCtorEq, false_or]

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report
