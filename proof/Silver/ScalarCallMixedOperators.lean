module

public import Silver.ScalarCallMixedOperands
public import Silver.ScalarPrecedenceRecognition

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed

structure OperatorGrammar (text : Source) (σ : Type) where
  read : Nat → Option (Nat × σ)
  At : Nat → Nat → σ → Prop
  recognizes : ∀ {p after op}, p ≤ text.length + 1 → (read p = some (after, op) ↔ At p after op)
  bounds : ∀ {p after op}, p ≤ text.length + 1 → At p after op → p < after ∧ after ≤ text.length + 1

theorem OperatorGrammar.absent_iff {text : Source} (operators : OperatorGrammar text σ) {p}
    (bounded : p ≤ text.length + 1) : operators.read p = none ↔ ¬ ∃ after op, operators.At p after op := by
  constructor
  · rintro absent ⟨after, op, found⟩
    rw [(operators.recognizes bounded).mpr found] at absent
    contradiction
  · intro absent
    cases read : operators.read p with
    | none => rfl
    | some pair => exact False.elim (absent ⟨pair.1, pair.2, (operators.recognizes bounded).mp read⟩)

/-- The accumulator always represents the entire source prefix ending at its
cursor. One token and one right operand extend it, preserving left association. -/
inductive TailAt {text : Source} (operators : OperatorGrammar text σ) (operand : Grammar text α)
    (applyOp : σ → α → α → α) : Parsed α → Parsed α → Prop
  | stop {left} : (¬ ∃ after op, operators.At left.after after op) → TailAt operators operand applyOp left left
  | next {left after op right result} : operators.At left.after after op → operand.At after right →
      TailAt operators operand applyOp (left.binary (applyOp op) right) result →
      TailAt operators operand applyOp left result

def readTail {text : Source} (operators : OperatorGrammar text σ) (operand : Grammar text α)
    (applyOp : σ → α → α → α) (left : Parsed α) : Option (Parsed α) :=
  match operators.read left.after with
  | none => some left
  | some (after, op) => do
    let right ← operand.read after
    if _ : text.length + 1 - right.after < text.length + 1 - left.after then
      readTail operators operand applyOp (left.binary (applyOp op) right)
    else none
termination_by text.length + 1 - left.after

theorem readTail_sound {text : Source} {operators : OperatorGrammar text σ} {operand : Grammar text α}
    {applyOp : σ → α → α → α} {left result : Parsed α} (bounded : left.after ≤ text.length + 1)
    (read : readTail operators operand applyOp left = some result) : TailAt operators operand applyOp left result := by
  rw [readTail] at read
  split at read
  · cases read
    exact .stop ((operators.absent_iff bounded).mp (by assumption))
  · rename_i after op found
    obtain ⟨right, parsed, tail⟩ := Option.bind_eq_some_iff.mp read
    split at tail
    · have token := (operators.recognizes bounded).mp found
      have limit := (operators.bounds bounded token).2
      have child := (operand.recognizes limit).mp parsed
      exact .next token child (readTail_sound (operand.bounds limit child).2 tail)
    · contradiction
termination_by text.length + 1 - left.after
decreasing_by assumption

theorem TailAt.complete_bounds {text : Source} {operators : OperatorGrammar text σ} {operand : Grammar text α}
    {applyOp : σ → α → α → α} {left result : Parsed α} (source : TailAt operators operand applyOp left result)
    (bounded : left.after ≤ text.length + 1) :
    readTail operators operand applyOp left = some result ∧ left.after ≤ result.after ∧ result.after ≤ text.length + 1 := by
  induction source with
  | stop absent => exact ⟨by rw [readTail, (operators.absent_iff bounded).mpr absent], Nat.le_refl _, bounded⟩
  | next token child _ ih =>
    have gap := operators.bounds bounded token
    have extent := operand.bounds gap.2 child
    obtain ⟨found, last, final⟩ := ih extent.2
    refine ⟨?_, Nat.le_trans (Nat.le_of_lt (Nat.lt_trans gap.1 extent.1)) last, final⟩
    rw [readTail, (operators.recognizes bounded).mpr token]
    simp only [(operand.recognizes gap.2).mpr child, Bind.bind, Option.bind]
    split
    · exact found
    · omega

def chain {text : Source} (operators : OperatorGrammar text σ) (first next : Grammar text α)
    (applyOp : σ → α → α → α) : Grammar text α where
  read := fun p => (first.read p).bind (readTail operators next applyOp)
  At := fun p result => ∃ head, first.At p head ∧ TailAt operators next applyOp head result
  recognizes := by
    intro p result bounded
    constructor
    · intro accepted
      obtain ⟨head, parsed, tail⟩ := Option.bind_eq_some_iff.mp accepted
      have original := (first.recognizes bounded).mp parsed
      exact ⟨head, original, readTail_sound (first.bounds bounded original).2 tail⟩
    · rintro ⟨head, parsed, tail⟩
      exact Option.bind_eq_some_iff.mpr ⟨head, (first.recognizes bounded).mpr parsed,
        (tail.complete_bounds (first.bounds bounded parsed).2).1⟩
  bounds := by
    rintro p result bounded ⟨head, parsed, tail⟩
    have headBounds := first.bounds bounded parsed
    have extent := (tail.complete_bounds headBounds.2).2
    exact ⟨Nat.lt_of_lt_of_le headBounds.1 extent.1, extent.2⟩

theorem chain_original {file : OriginalFile} {caller embed} {operators : OperatorGrammar file.prefixBytes σ}
    {first next : Grammar file.prefixBytes α} {applyOp : σ → α → α → α}
    (headSource : first.Original caller embed) (nextSource : next.Original caller embed)
    (allowed : ∀ op a b, (embed a).Readable caller → (embed b).Readable caller → (embed (applyOp op a b)).Readable caller)
    (calls : ∀ op a b key, key ∈ (embed (applyOp op a b)).calls → key ∈ (embed a).calls ∨ key ∈ (embed b).calls) :
    (chain operators first next applyOp).Original caller embed := by
  rintro p result started bounded ⟨head, source, tail⟩
  have initial := headSource started bounded source
  obtain ⟨advance, limit⟩ := first.bounds bounded source
  clear source
  induction tail with
  | stop => exact initial
  | next token child _ ih =>
    have gap := operators.bounds limit token
    have extent := next.bounds gap.2 child
    have nextFacts := nextSource (by omega) gap.2 child
    apply ih
    · exact binary_facts initial nextFacts (Nat.le_of_lt advance) (Nat.le_of_lt gap.1) (Nat.le_of_lt extent.1)
        (allowed _ _ _) (calls _ _ _)
    · exact Nat.lt_trans advance (Nat.lt_trans gap.1 extent.1)
    · exact extent.2

end Silver.ScalarFunctions.Occurrence.Mixed
