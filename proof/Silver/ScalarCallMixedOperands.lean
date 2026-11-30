module

public import Silver.ScalarCallNestedInputs

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed

/-- The term and occurrences returned by a typed operand at its actual cursor. -/
structure Value (α : Type) where
  term : α
  entries : List (Entry ExpressionActual)

abbrev Parsed (α : Type) := ParsedInput (Value α)

def Parsed.input (embed : α → ExpressionActual) (result : Parsed α) : ParsedInput ReadExpression :=
  ⟨result.after, ⟨embed result.value.term, result.value.entries⟩⟩

def Parsed.unary (make : α → β) (after : Nat) (value : Parsed α) : Parsed β :=
  ⟨after, ⟨make value.value.term, value.value.entries⟩⟩

def Parsed.binary (make : α → β → γ) (left : Parsed α) (right : Parsed β) : Parsed γ :=
  ⟨right.after, ⟨make left.value.term right.value.term, left.value.entries ++ right.value.entries⟩⟩

abbrev Facts (file : OriginalFile) (caller : Caller) (embed : α → ExpressionActual) (start : Nat) (value : Parsed α) :=
  PayloadFacts file caller start (value.input embed)

theorem unary_facts {file caller} {source : α → ExpressionActual} {target : β → ExpressionActual}
    {make : α → β} {result : Parsed α} {start inner after}
    (facts : Facts file caller source inner result) (starts : start ≤ inner) (ends : result.after ≤ after)
    (readable : (source result.value.term).Readable caller → (target (make result.value.term)).Readable caller)
    (calls : ∀ key ∈ (target (make result.value.term)).calls, key ∈ (source result.value.term).calls) :
    Facts file caller target start (result.unary make after) := by
  refine ⟨readable facts.term, facts.unique, facts.readable, ?_, fun key member => facts.calls key (calls key member)⟩
  intro entry member
  obtain ⟨unit, first, progress, last⟩ := facts.inside entry member
  exact ⟨unit, Nat.le_trans (Nat.sub_le_sub_right starts _) first, progress,
    Nat.le_trans last (Nat.sub_le_sub_right ends _)⟩

/-- Successful operands separated by an operator cannot have a common
original occurrence, even in a unit whose packed offset is nonzero. -/
theorem binary_facts {file caller} {lhs : α → ExpressionActual} {rhs : β → ExpressionActual}
    {target : γ → ExpressionActual} {make : α → β → γ} {left : Parsed α} {right : Parsed β} {start next}
    (l : Facts file caller lhs start left) (r : Facts file caller rhs next right)
    (ordered : start ≤ left.after) (apart : left.after ≤ next) (ends : next ≤ right.after)
    (readable : (lhs left.value.term).Readable caller → (rhs right.value.term).Readable caller →
      (target (make left.value.term right.value.term)).Readable caller)
    (calls : ∀ key ∈ (target (make left.value.term right.value.term)).calls,
      key ∈ (lhs left.value.term).calls ∨ key ∈ (rhs right.value.term).calls) :
    Facts file caller target start (left.binary make right) := by
  have gap : (file.site ⟨start, left.after⟩).span.after ≤ (file.site ⟨next, right.after⟩).span.first :=
    Nat.sub_le_sub_right apart _
  refine ⟨readable l.term r.term, ?_, ?_, ?_, ?_⟩
  · change (List.map _ (left.value.entries ++ right.value.entries)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨l.unique, r.unique, ?_⟩
    intro site first other last equal
    obtain ⟨a, memberA, rfl⟩ := List.mem_map.mp first
    obtain ⟨b, memberB, rfl⟩ := List.mem_map.mp last
    have leftSpan := l.inside a memberA
    have rightSpan := r.inside b memberB
    have disjoint := Nat.lt_of_lt_of_le leftSpan.2.2.1 (Nat.le_trans leftSpan.2.2.2 (Nat.le_trans gap rightSpan.2.1))
    exact (Nat.ne_of_lt disjoint) (congrArg (fun site : Site => site.span.first) equal)
  · intro entry member
    rcases List.mem_append.mp member with before | after
    · exact l.readable entry before
    · exact r.readable entry after
  · intro entry member
    rcases List.mem_append.mp member with before | after
    · obtain ⟨unit, lo, progress, hi⟩ := l.inside entry before
      exact ⟨unit, lo, progress, Nat.le_trans hi (Nat.sub_le_sub_right (Nat.le_trans apart ends) _)⟩
    · obtain ⟨unit, lo, progress, hi⟩ := r.inside entry after
      exact ⟨unit, Nat.le_trans (Nat.sub_le_sub_right (Nat.le_trans ordered apart) _) lo, progress, hi⟩
  · intro key member
    rcases calls key member with before | after
    · obtain ⟨entry, present, same⟩ := l.calls key before
      exact ⟨entry, List.mem_append_left _ present, same⟩
    · obtain ⟨entry, present, same⟩ := r.calls key after
      exact ⟨entry, List.mem_append_right _ present, same⟩

/-- Read a single kind of operand. The grammar and its recognition theorem
keep the full original extent available for composition with a surrounding call. -/
structure Grammar (text : Source) (α : Type) where
  read : Nat → Option (Parsed α)
  At : Nat → Parsed α → Prop
  recognizes : ∀ {p v}, p ≤ text.length + 1 → (read p = some v ↔ At p v)
  bounds : ∀ {p v}, p ≤ text.length + 1 → At p v → p < v.after ∧ v.after ≤ text.length + 1

def Grammar.Original {file : OriginalFile} (g : Grammar file.prefixBytes α) (caller : Caller)
    (embed : α → ExpressionActual) : Prop :=
  ∀ {p v}, file.first ≤ p → p ≤ file.prefixBytes.length + 1 → g.At p v → Facts file caller embed p v

end Silver.ScalarFunctions.Occurrence.Mixed
