/-- Each additional open charged one or more original bytes. The
    source allowance bounds the count even if there are no operands. -/
theorem additional_fits (limit : Nat) (text : Source) (size : text.length ≤ limit)
    (current : OpeningRun) (bounded : current.position ≤ text.length + 1)
    (count : current.additional < current.position) :
    let run := openings text current.position current.additional bounded
    run.additional < run.position ∧ run.additional ≤ limit := by
  have h := openings_bounds text current.position current.additional bounded
  dsimp only at h ⊢
  omega

theorem private_count (calls : Calls) (source : Interpreted calls)
    (text : Source) (valid : PrivateText text)
    (token : ∀ p, p ≤ text.length + 1 → calls.symbol text p 40 = symbol text p 40)
    (p : Nat) (positive : 0 < p) (bounded : p ≤ text.length + 1) :
    let run := calls.readOpenings text p
    run.additional < run.position ∧ run.additional ≤ 4265 := by
  rw [interpreted_read calls source text valid token p positive bounded]
  exact additional_fits 4265 text valid.2 ⟨p, 0⟩ bounded positive

theorem private_source : Checked Source.trial715SpecTokens Source.trial715BodyTokens := by
  constructor <;> decide +kernel

theorem private_bytes :
    Source.lex Source.trial715Spec = some Source.trial715SpecTokens ∧
    Source.lex Source.trial715Body = some Source.trial715BodyTokens ∧
    Checked Source.trial715SpecTokens Source.trial715BodyTokens :=
  ⟨Source.trial715SpecTokens_correct, Source.trial715BodyTokens_correct, private_source⟩

/-- Advancing past a real byte makes room for another unmatched open.
    This is arithmetic on natural numbers. The selected native contracts
    separately check the machine arithmetic and the state transitions. -/
theorem increment_fits {limit position after leading nested depth : Nat}
    (step : position < after) (bound : after ≤ limit + 1)
    (groups : leading + nested < position) (level : depth < position) :
    leading + 1 ≤ limit ∧ nested + 1 ≤ limit ∧
    leading + 1 + nested < after ∧ leading + (nested + 1) < after ∧
    depth + 1 ≤ limit ∧ depth + 1 < after := by
  omega
