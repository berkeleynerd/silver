module

public import Silver.LocalInputSourceLexical

@[expose] public section

namespace Silver.LocalInput.Scanner

open Guarded

set_option maxHeartbeats 1200000

def number (text : Source) (pos : Nat) : DecimalResult :=
  let p := next text pos
  if p = 0 then invalidDecimal else decimalAt text p

theorem number_source {text : Source} {pos : Nat} (ok : (number text pos).after ≠ 0) :
    DecimalAt text (next text pos) (number text pos).value (number text pos).after := by
  unfold number at *
  dsimp only at *
  split at ok
  · exact (ok rfl).elim
  · rename_i live
    rw [ite_eq_right live]
    exact decimalAt_sound _ _ ok

theorem number_bounds {text : Source} {pos : Nat} (ok : (number text pos).after ≠ 0) :
    pos ≠ 0 ∧ pos < (number text pos).after ∧ (number text pos).after ≤ text.length + 1 ∧
      (number text pos).value ≤ maxSourceLength := by
  have live : next text pos ≠ 0 := by
    intro h
    exact ok (by simp [number, h, invalidDecimal])
  have first := next_bounds live
  have parsed := decimalAt_bounds (number_source ok)
  exact ⟨Nat.ne_of_gt first.1, Nat.lt_of_le_of_lt first.2.1 parsed.1, parsed.2⟩

/-- The value retained by the source reading. The machine only uses the
closing position and the length. Decoding itself is independent of both. -/
def chars (text : Source) (pos : Nat) : Source :=
  if pos > text.length then []
  else if Cursor.byteAt text pos = 34 then
    if pos < text.length ∧ Cursor.byteAt text (pos + 1) = 34 then
      34 :: chars text (pos + 2)
    else []
  else Cursor.byteAt text pos :: chars text (pos + 1)
termination_by text.length + 1 - pos
decreasing_by all_goals omega

theorem chars_decode {text bytes : Source} {pos last : Nat}
    (parsed : Output.LiteralAt text pos bytes last) : chars text pos = bytes := by
  induction parsed with
  | close bound quote stop =>
    rw [chars]
    simp [Nat.not_lt.mpr bound, quote, stop]
  | quote bound quote next rest ih =>
    rw [chars]
    simp [Nat.not_lt.mpr (Nat.le_of_lt bound), quote, bound, next, ih]
  | character bound different printable encoded rest ih =>
    rw [chars]
    simp [Nat.not_lt.mpr bound, different, ih]

def literal (text : Source) (pos : Nat) : DecimalResult :=
  let first := next text pos
  if first = 0 then invalidDecimal
  else if first ≤ text.length ∧ Cursor.byteAt text first = 34 ∧
      Output.literalEnd text (first + 1) ≠ 0 then
    ⟨Output.literalEnd text (first + 1), literalLength text (first + 1)⟩
  else invalidDecimal

def contents (text : Source) (pos : Nat) := chars text (next text pos + 1)

theorem literal_source {text : Source} {pos : Nat} (ok : (literal text pos).after ≠ 0) :
    0 < next text pos ∧ next text pos ≤ text.length ∧ Cursor.byteAt text (next text pos) = 34 ∧
    Output.LiteralAt text (next text pos + 1) (contents text pos) (literal text pos).after ∧
    (contents text pos).length = (literal text pos).value := by
  unfold literal at *
  dsimp only at *
  split at ok
  · exact (ok rfl).elim
  · rename_i first
    rw [ite_eq_right first]
    split at ok
    · rename_i matchLit
      rw [ite_eq_left matchLit]
      obtain ⟨bytes, parsed⟩ := Output.literalAt_sound _ _ matchLit.2.2
      rw [contents, chars_decode parsed]
      exact ⟨Nat.pos_of_ne_zero first, matchLit.1, matchLit.2.1, parsed,
        (literalLength_decodes parsed).symm⟩
    · exact (ok rfl).elim

theorem literal_valid {text : Source} {pos : Nat} (valid : Names.ValidText text)
    (ok : (literal text pos).after ≠ 0) :
    (Sequence.Effect.output (contents text pos)).Valid := by
  have parsed := (literal_source ok).2.2.2.1
  have bounds := Output.literalAt_bounds parsed
  exact ⟨Nat.le_trans (by omega) valid.2, bounds.2.2⟩

theorem number_bound (text : Source) (pos : Nat) :
    (number text pos).after ≤ text.length + 1 := by
  by_cases fail : (number text pos).after = 0
  · rw [fail]; exact Nat.zero_le _
  · exact (number_bounds fail).2.2.1

theorem literal_bound (text : Source) (pos : Nat) :
    (literal text pos).after ≤ text.length + 1 := by
  by_cases fail : (literal text pos).after = 0
  · rw [fail]; exact Nat.zero_le _
  · exact (Output.literalAt_bounds (literal_source fail).2.2.2.1).2.1

def flag (text : Source) (pos : Nat) : Nat × Bool :=
  let name := identifier text pos
  let value := isWord text name .trueK
  (if value || isWord text name .falseK then name.after else 0, value)

/-- The comparison bit specifies which comparison occurred. -/
def comparison (text : Source) (pos : Nat) : Nat × Bool :=
  let eq := take text pos .equal
  if eq ≠ 0 then (eq, false) else (take text pos .unequal, true)

end Silver.LocalInput.Scanner
