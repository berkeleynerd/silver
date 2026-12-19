module

public import Silver.ScalarWorkerReader

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader

open PackageBindings

def current (text : Source) (pos : Nat) : NameSpan :=
  Reader.identifier text (Cursor.triviaPosition text pos)

def wordAt (text : Source) (s : String) (n : NameSpan) : Bool :=
  Named.nameIs text n.first n.after (s.toList.map Char.toNat)

def startsWord (text : Source) (pos : Nat) : Prop :=
  (current text pos).first ≠ 0 ∧ (current text pos).after > Cursor.triviaPosition text pos

/-- A complete walk from Body_First to the exclusive Body_After. Trivia is
skipped before the closing test, then a successful identifier consumes its
whole span. Every other iteration consumes the next nontrivia byte. -/
inductive Walk (text : Source) (stop : Nat) : Nat → List NameSpan → Prop where
  | done {p} (closed : stop ≤ p ∨ stop ≤ Cursor.triviaPosition text p) : Walk text stop p []
  | word {p tail} (reading : p < stop) (inside : Cursor.triviaPosition text p < stop)
      (success : startsWord text p) (rest : Walk text stop (current text p).after tail) :
      Walk text stop p (current text p :: tail)
  | byte {p tail} (reading : p < stop) (inside : Cursor.triviaPosition text p < stop)
      (failure : ¬startsWord text p) (rest : Walk text stop (Cursor.triviaPosition text p + 1) tail) :
      Walk text stop p tail

theorem Grammar.walk {g : Grammar} {text stop p seen} (ok : g.block text stop p seen = true) :
    ∃ words, Walk text stop p words ∧
      (∀ n ∈ words, wordAt text g.loopWord n = false) ∧
      (seen || words.any (wordAt text g.blockWord)) = true := by
  rw [Grammar.block] at ok
  split at ok
  · contradiction
  split at ok
  · rename_i stopNow
    exact ⟨[], .done (.inl stopNow), by simp, by simp [ok]⟩
  rename_i before
  dsimp only at ok
  split at ok
  · rename_i stopNow
    exact ⟨[], .done (.inr stopNow), by simp, by simp [ok]⟩
  rename_i inside
  split at ok
  · rename_i success
    split at ok
    · contradiction
    rename_i allowed
    obtain ⟨rest, walked, clean, began⟩ := Grammar.walk ok
    refine ⟨current text p :: rest,
      .word (Nat.lt_of_not_ge before) (Nat.lt_of_not_ge inside) success walked, ?_, ?_⟩
    · intro n member
      rcases List.mem_cons.mp member with rfl | later
      · exact Bool.eq_false_iff.mpr allowed
      · exact clean n later
    · rw [List.any_cons, ← Bool.or_assoc]
      exact began
  · rename_i failed
    obtain ⟨rest, walked, clean, began⟩ := Grammar.walk ok
    exact ⟨rest, .byte (Nat.lt_of_not_ge before) (Nat.lt_of_not_ge inside) failed walked, clean, began⟩
termination_by stop - p
decreasing_by
  all_goals
    have lower := (Cursor.triviaPosition_bounds text p (by omega) (by omega)).1
    omega

/-- A successful complete reader identifies a block and excludes the
counted-loop keyword at every scanned name, independent of comments and
identifiers containing either spelling as a substring. -/
theorem Complete.function_block {text start info ds ws} (h : Complete text start info ds ws) :
    let item := info.routineAt 4
    ∃ words, Walk text item.bodyAfter item.bodyFirst words ∧
      (∀ n ∈ words, wordAt text "loop" n = false) ∧
      ∃ n ∈ words, wordAt text "begin" n = true := by
  obtain ⟨words, walked, clean, began⟩ := Grammar.walk h.block
  rw [Bool.false_or] at began
  exact ⟨words, walked, clean, List.any_eq_true.mp began⟩

end Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader
