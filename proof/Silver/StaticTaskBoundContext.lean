module

public import Silver.StaticTaskInventory

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application

namespace BodyContext

private theorem later (text : Source) (state : Names.State) (first last : Nat)
    (present : (Names.contextTail text state first last).after ≠ 0) :
    state.context.after ≤ (Names.contextTail text state first last).after := by
  rw [Names.contextTail] at present ⊢
  split at present
  · rename_i bounded
    rw [dite_eq_left bounded]
    split at present
    · exact False.elim (present rfl)
    · rename_i nonzero
      rw [ite_eq_right nonzero]
      split at present
      · rename_i complete
        rw [ite_eq_left complete]
        exact Nat.le_refl _
      · rename_i active
        rw [ite_eq_right active]
        dsimp only at present ⊢
        split at present
        · exact False.elim (present rfl)
        · rename_i live
          rw [ite_eq_right live]
          exact Nat.le_trans ((Names.contextStep_progress text state first last bounded).2.resolve_left live).1
            (later text _ first last present)
  · exact False.elim (present rfl)
termination_by 2 * (text.length + 1 - state.context.after) + (if state.complete then 0 else 1)
decreasing_by
  have progress := Names.contextStep_progress text state first last (by assumption)
  rcases progress.2 with zero | ⟨monotone, complete | advancing⟩
  all_goals cases finished : (Names.contextStep text state first last).complete <;> simp_all +zetaDelta <;> omega

private theorem consumed {text : Source} {start : Nat} (positive : start ≠ 0)
    (bounded : start ≤ text.length + 1) {word : String} (nonempty : 0 < word.toList.length)
    (read : Names.take text start word true ≠ 0) (mode : Names.Mode) :
    (Names.contextTail text {context := {after := Names.take text start word true}, mode} 0 0).after ≠ start := by
  intro same
  have advance := ((Names.take_progress text start word true bounded nonempty).resolve_left read).1
  have live := later text {context := {after := Names.take text start word true}, mode} 0 0
    (fun zero => positive (same.symm.trans zero))
  rw [same] at live
  exact Nat.not_le.mpr advance live

/-- With and use both need a successful keyword. Neither can leave the
cursor unchanged at the original package body start. -/
theorem empty {text : Source} {start : Nat} (positive : start ≠ 0)
    (same : (Names.readContext text start).after = start) :
    Names.readContext text start = {after := start} := by
  have bounded := Names.readContext_bound text start 0 0
  rw [same] at bounded
  have first : Names.contextStep text {context := {after := start}} 0 0 =
      if Names.take text start "with" true ≠ 0 then
        {context := {after := Names.take text start "with" true}, mode := .withName}
      else if Names.take text start "use" true ≠ 0 then
        {context := {after := Names.take text start "use" true}, mode := .useName}
      else {context := {after := start}, complete := true} := by
    simp [Names.contextStep, positive]
  unfold Names.readContext at same ⊢
  rw [Names.contextTail] at same ⊢
  simp +instances only [Names.initialState, bounded, ↓reduceDIte, positive, Bool.false_eq_true, ↓reduceIte,
    first] at same ⊢
  by_cases withClause : Names.take text start "with" true = 0
  · simp +instances only [withClause, ne_eq, not_true_eq_false, ↓reduceIte] at same ⊢
    by_cases useClause : Names.take text start "use" true = 0
    · simp +instances only [useClause, not_true_eq_false, ↓reduceIte, positive]
      rw [Names.contextTail]
      simp [bounded, positive]
    · simp +instances only [useClause, not_false_eq_true, ↓reduceIte] at same
      exact False.elim (consumed positive bounded (by decide) useClause .useName same)
  · simp +instances only [withClause, ne_eq, not_false_eq_true, ↓reduceIte] at same
    exact False.elim (consumed positive bounded (by decide) withClause .withName same)

/-- Inspect_Tasks has a guard before the body header that is stronger
than the general package reader's contract. Recover it from the actual
return equation, so a stand-alone prefix cannot claim this property. -/
theorem guard {ctx : CurrentTools.Context} {sources : ApplicationUnits.Bundle}
    {a : Inventory ctx sources} {bounded : sources.Representable}
    (admitted : inspect ctx sources bounded = some a) :
    (Names.readContext (sources.prefix .packageBody) (sources.units .packageBody).first).after =
      (sources.units .packageBody).first := by
  apply Classical.byContradiction
  intro changed
  have reject := bne_iff_ne.mpr changed
  have stopped : inspect ctx sources bounded = none := by
    cases charged : ApplicationAdmission.chargeUnits (ctx.callbacks sources bounded)
        sources ApplicationAdmission.originalKinds Compose.maxConcatenations <;>
      simp only [inspect, charged, reject, ↓reduceIte, Option.bind_eq_bind] <;>
      repeat' first | rfl | split
  rw [stopped] at admitted
  contradiction

end BodyContext
end Silver.Packages.ProtectedObjects.StaticTasks
