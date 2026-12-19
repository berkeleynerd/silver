module

public import Silver.ScalarWorkerPolicyExport

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

/-- Fixed fields preserve their printed order. Each variable triple is
an arbitrary permutation of the three actual object declarations. -/
inductive Words (n : Names) : List Field → List String → Prop
  | nil : Words n [] []
  | fixed {s fs xs} : Words n fs xs → Words n (.fixed s :: fs) (s :: xs)
  | triple {a b c fs xs} : [a,b,c].Perm (objects n) → Words n fs xs →
      Words n (.triple :: fs) (a :: b :: c :: xs)

variable {n : Names} {main : Bool}

theorem Widths.objects_small (sizes : Widths n) : Small (objects n) := by
  intro key member
  simp only [objects, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact sizes.singleton
  · exact sizes.declarations 1 (by decide) (by decide)
  · exact sizes.declarations 2 (by decide) (by decide)

theorem perm_checked {xs ys : List String} (order : xs.Perm ys) : setMatches ys xs = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true order.length_eq,
    List.all_eq_true.mpr (fun _ hit => decide_eq_true (order.mem_iff.mpr hit))⟩

theorem Words.checked {fs xs} (written : Words n fs xs) :
    fields n fs xs = true ∧ xs.length = (fs.map Field.width).sum := by
  induction written with
  | nil => exact ⟨rfl,rfl⟩
  | fixed _ ih =>
    simp only [fields, beq_self_eq_true, ih.1, Bool.and_self, List.length_cons,
      List.map_cons, List.sum_cons, Field.width, ih.2, Nat.add_comm, true_and]
  | triple order _ ih =>
    simp only [fields, perm_checked order, ih.1, Bool.and_self, List.length_cons,
      List.map_cons, List.sum_cons, Field.width, ih.2, true_and]
    omega

private def Fits (fs : List Field) : Prop := ∀ s, Field.fixed s ∈ fs → s.length ≤ Ali.maxWord

private theorem Words.small {fs xs} (written : Words n fs xs) (sizes : Widths n)
    (fits : Fits fs) : Small xs := by
  induction written with
  | nil => exact fun _ h => by contradiction
  | fixed _ ih =>
    intro s member
    rcases List.mem_cons.mp member with rfl | later
    · exact fits _ (.head _)
    · exact ih (fun x h => fits x (.tail _ h)) s later
  | triple order _ ih =>
    intro s member
    rw [List.mem_cons, List.mem_cons, List.mem_cons] at member
    rcases member with h | h | h | later
    · exact sizes.objects_small s (order.mem_iff.mp (by simp [h]))
    · exact sizes.objects_small s (order.mem_iff.mp (by simp [h]))
    · exact sizes.objects_small s (order.mem_iff.mp (by simp [h]))
    · exact ih (fun x h => fits x (.tail _ h)) s later

private theorem fits_append (a b : List Field) : Fits (a ++ b) ↔ Fits a ∧ Fits b := by
  simp only [Fits, List.mem_append]
  grind

private theorem fits_fixed (xs : List String) : Fits (fixed xs) ↔ Small xs := by
  simp [Fits, fixed, Small]

private theorem small_append (a b : List String) : Small (a ++ b) ↔ Small a ∧ Small b := by
  simp only [Small, List.mem_append]
  grind

private theorem profile_small (sizes : Widths n) (m : Bool) (e : Entity) : Small (e.profile n m) := by
  have library : n.base.libraryName.length ≤ Ali.maxWord := sizes.owner .root false
  cases e <;> cases m <;>
    simp [Small, Entity.profile, Entity.kind, Entity.worker, library] <;>
    decide

private theorem effect_small (sizes : Widths n) (worker : Bool) (label : String)
    (which : label = "proper" ∨ label = "refined") : Small (effectNames n worker label) := by
  rcases which with rfl | rfl <;> cases worker <;>
    simp [Small, effectNames, sizes.singleton] <;> decide

private theorem end_small (sizes : Widths n) (e : Entity) : Small (entryCalls n e) := by
  unfold entryCalls
  cases e.computes n.first <;> simp [Small, sizes.entry] <;> decide

private theorem flag_small (pkg : Bool) (e : Entity) : Small (flags pkg e) := by
  cases pkg <;> cases e <;> simp [Small, flags, Entity.worker] <;> decide

private theorem init_small (pkg : Bool) : Fits (if pkg then initializers else []) ∧
    Fits (if pkg then locals else []) := by
  cases pkg <;> simp [Fits, initializers, locals] <;> decide

private theorem globals_small (sizes : Widths n) (m : Bool) (e : Entity) : Fits (globals n m e) := by
  have calls : Small callsPart := by simp [Small, callsPart]; decide
  simp only [globals, fits_append, fits_fixed, small_append]
  exact ⟨⟨⟨⟨⟨⟨profile_small sizes _ _, effect_small sizes _ _ (.inl rfl)⟩,
    effect_small sizes _ _ (.inr rfl)⟩, (init_small _).1⟩, calls⟩, (init_small _).2⟩,
    flag_small _ _, end_small sizes _⟩

/-- The producer emits the count followed by the unordered direct
callees. Each lock record names the representative chosen for this
singleton. Only globals have the variable-width trailer. -/
def Arguments (n : Names) (m : Bool) (e : Entity) (xs : List String) : Stage → Prop
  | .empty => False
  | .instanceRow => xs = [n.base.worker (if e = .first then 1 else 2), "1"]
  | .direct => ∃ ys, xs = toString (directNames n e).length :: ys ∧ ys.Perm (directNames n e)
  | .dependencies => xs = ["0"]
  | .locking => xs = [n.base.singleton, representative n e]
  | .globals =>
    Words n (globals n m e) xs ∧
    ∃ rest, (xs.map String.toList).drop 2 = (e.kind m).toList :: rest ∧
      StaticTasks.Graph.Entries.EndsWith
        (if e.computes n.first then some n.base.entryName.toList else none) rest

private theorem direct_length (n : Names) (e : Entity) :
    (toString (directNames n e).length).length ≤ Ali.maxWord := by
  have short : (directNames n e).length < 10 := by
    unfold directNames Entity.targets
    rw [List.length_map]
    split
    · decide
    · split <;> decide
  rw [Nat.toString_eq_repr, Nat.repr_of_lt short, String.length_singleton]
  decide

theorem arguments_checked {e stage xs} (sizes : Widths n) (written : Arguments n main e xs stage) :
    stage ≠ .empty ∧ 1 ≤ xs.length ∧ Small xs ∧ operands n main e xs stage = true := by
  cases stage with
  | empty => exact False.elim written
  | instanceRow =>
    have name := sizes.declarations (if e = .first then 1 else 2)
      (by split <;> decide) (by split <;> decide)
    unfold Arguments at written
    subst xs
    exact ⟨by decide, by simp, by simp [Small, name]; decide, decide_eq_true rfl⟩
  | direct =>
    obtain ⟨ys, rfl, perm⟩ := written
    refine ⟨by decide, Nat.succ_pos _, ?_, Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, perm_checked perm⟩⟩
    intro x member
    rcases List.mem_cons.mp member with rfl | hit
    · exact direct_length n e
    · obtain ⟨owner, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hit)
      exact sizes.owner owner false
  | dependencies =>
    unfold Arguments at written
    subst xs
    exact ⟨by decide, by decide, by simp [Small]; decide, rfl⟩
  | locking =>
    unfold Arguments at written
    subst xs
    have width : (representative n e).length ≤ Ali.maxWord := sizes.owner _ false
    exact ⟨by decide, by simp, by simp [Small, sizes.singleton, width], decide_eq_true rfl⟩
  | globals =>
    obtain ⟨shape, _⟩ := written
    obtain ⟨checked, size⟩ := shape.checked
    obtain ⟨length, bound⟩ := globals_width n main e
    have positive : 3 < width main n.first e := by unfold width; repeat' first | split | decide
    exact ⟨by decide, by omega, shape.small sizes (globals_small sizes main e),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), checked⟩⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
