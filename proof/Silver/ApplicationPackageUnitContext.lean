module

public import Silver.Names

@[expose] public section

namespace Silver.Names

private theorem context_tail_after (text : Source) (state : Names.State) (first last : Nat)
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
            (context_tail_after text _ first last present)
  · exact False.elim (present rfl)
termination_by 2 * (text.length + 1 - state.context.after) + (if state.complete then 0 else 1)
decreasing_by
  have progress := Names.contextStep_progress text state first last (by assumption)
  rcases progress.2 with zero | ⟨monotone, complete | advancing⟩
  all_goals cases finished : (Names.contextStep text state first last).complete <;> simp_all +zetaDelta <;> omega

theorem readContext_after {text : Source} {position first last : Nat}
    (present : (Names.readContext text position first last).after ≠ 0) :
    position ≤ (Names.readContext text position first last).after :=
  context_tail_after text _ first last present

theorem readContext_first_positive {text : Source} {position first last : Nat}
    (present : (readContext text position first last).after ≠ 0) : 1 ≤ position := by
  cases position with
  | zero =>
    unfold readContext at present
    rw [contextTail] at present
    simp [invalidContext] at present
  | succ => omega

end Silver.Names
