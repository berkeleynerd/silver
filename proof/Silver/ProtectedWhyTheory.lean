module

public import Silver.ProtectedWhyCounting

@[expose] public section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why

structure Theory where
  main : Bool
  groups : List Group

def Theory.events (t : Theory) : List Notice :=
  [.beginTheory] ++ t.groups.flatMap Group.events ++ [.endTheory t.main]

def Theory.issued (t : Theory) := if t.main then (t.groups.map Group.issued).sum else 0

def Theory.Genuine (owner : Owner) (t : Theory) :=
  t.main = true → ∀ group ∈ t.groups, group.Genuine owner

private theorem groups_fold (owner : Owner) (groups : List Group) (s : Count) :
    let last := (groups.flatMap Group.events).foldl (count owner) s
    last.result = s.result ∧
    ((∀ g ∈ groups, g.Genuine owner) → s.theory.goals ≤ 2 →
      last.theory = ⟨min 2 (s.theory.goals + (groups.map Group.issued).sum), s.theory.invalid⟩) := by
  induction groups generalizing s with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro _ bound
    simp [Nat.min_eq_right bound]
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.map_cons, List.sum_cons]
    obtain ⟨kept, tally⟩ := g.fold owner s
    obtain ⟨later, result⟩ := ih (g.events.foldl (count owner) s)
    refine ⟨later.trans kept, ?_⟩
    intro genuine bound
    have added := tally (genuine g List.mem_cons_self) bound
    rw [result (fun v h => genuine v (List.mem_cons_of_mem g h))
      (by rw [added]; exact Nat.min_le_left ..), added]
    dsimp only
    congr 1
    omega

private theorem commit_once {prior n : Nat} (limited : prior + n ≤ 1) :
    Result.commit ⟨decide (0 < prior), false⟩ ⟨min 2 n, false⟩ =
      ⟨decide (0 < prior + n), false⟩ := by
  have small : n = 0 ∨ n = 1 := by omega
  rcases small with rfl | rfl
  · simp [Result.commit]
  · have zero : prior = 0 := by omega
    subst prior
    rfl

theorem Theory.fold (owner : Owner) (t : Theory) (genuine : t.Genuine owner) (s : Count) (prior : Nat)
    (before : s.result = ⟨decide (0 < prior), false⟩) (limited : prior + t.issued ≤ 1) :
    (t.events.foldl (count owner) s).result = ⟨decide (0 < prior + t.issued), false⟩ := by
  let start := {s with theory := {}}
  obtain ⟨kept, total⟩ := groups_fold owner t.groups start
  have same := kept.trans before
  simp only [events, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (count owner ((t.groups.flatMap Group.events).foldl (count owner) start)
    (.endTheory t.main)).result = _
  cases main : t.main with
  | false => simp only [count, Bool.false_eq_true, ↓reduceIte, same, issued, main, Nat.add_zero]
  | true =>
    have tally := total (genuine main) (by exact Nat.zero_le _)
    change _ = Tally.mk (min 2 (0 + _)) false at tally
    simp only [Nat.zero_add] at tally
    simp only [count, ↓reduceIte, same, tally, issued, main]
    apply commit_once
    simpa only [issued, main, ↓reduceIte] using limited

/-- With at most one qualified occurrence overall, even across
separate theories, the final flag is exact. Other theories impose no conditions on their
labels, and labels in unannotated lists contribute no obligation. -/
theorem theories_fold (owner : Owner) (theories : List Theory)
    (genuine : ∀ t ∈ theories, t.Genuine owner) (s : Count) (prior : Nat)
    (before : s.result = ⟨decide (0 < prior), false⟩)
    (limited : prior + (theories.map Theory.issued).sum ≤ 1) :
    ((theories.flatMap Theory.events).foldl (count owner) s).result =
      ⟨decide (0 < prior + (theories.map Theory.issued).sum), false⟩ := by
  induction theories generalizing s prior with
  | nil => exact before
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at limited
    simp only [List.flatMap_cons, List.foldl_append, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact ih (fun v h => genuine v (List.mem_cons_of_mem t h)) _ _
      (t.fold owner (genuine t List.mem_cons_self) s prior before (by omega)) limited

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
