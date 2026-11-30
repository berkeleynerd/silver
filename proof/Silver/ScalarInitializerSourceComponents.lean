module

public import Silver.ScalarInitializerOriginalComponents

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence

structure AggregateReading (α β : Type) where
  rows : List (Component α × β)
  after : Nat

/-- The last component ends at its expression cursor. Every other component
must be followed by the written comma. A failed token read returns zero. -/
def aggregateNext (text : Source) (after remaining : Nat) : Nat :=
  if remaining = 0 then after else Compose.fixedAfter text after "," false

def readAggregateValues {text : Source} (g : Mixed.Grammar text α) (check : Component α → Option β) :
    Nat → Nat → Option (AggregateReading α β)
  | 0, position => if position = 0 then none else some ⟨[], position⟩
  | count + 1, position => do
    if position = 0 then none else
      let parsed ← g.read position
      let component : Component α := ⟨position, parsed⟩
      let fact ← check component
      let tail ← readAggregateValues g check count (aggregateNext text parsed.after count)
      return ⟨(component, fact) :: tail.rows, tail.after⟩

/-- Both the grammar and the component check close over the original
declaration state. Newly allocated cells cannot affect later RHSs. -/
inductive AggregateValuesAt {text : Source} (g : Mixed.Grammar text α) (check : Component α → Option β) :
    Nat → Nat → AggregateReading α β → Prop
  | done {p} : p ≠ 0 → AggregateValuesAt g check 0 p ⟨[], p⟩
  | next {n p v b tail} : p ≠ 0 → g.At p v → check ⟨p, v⟩ = some b →
      AggregateValuesAt g check n (aggregateNext text v.after n) tail →
      AggregateValuesAt g check (n + 1) p ⟨(⟨p, v⟩, b) :: tail.rows, tail.after⟩

theorem AggregateValuesAt.positive {g : Mixed.Grammar text α} {check : Component α → Option β} {n p out}
    (source : AggregateValuesAt g check n p out) : p ≠ 0 := by
  cases source <;> assumption

private theorem aggregateNext_bound (text : Source) (after n : Nat) (bound : after ≤ text.length + 1) :
    aggregateNext text after n ≤ text.length + 1 := by
  unfold aggregateNext
  split
  · exact bound
  · exact Compose.fixedAfter_result_bound text after "," false (by decide)

private theorem aggregateNext_progress {text : Source} {after n : Nat} (bound : after ≤ text.length + 1)
    (present : aggregateNext text after n ≠ 0) : after ≤ aggregateNext text after n := by
  unfold aggregateNext at present ⊢
  split at present
  · rename_i last; rw [ite_eq_left last]; exact Nat.le_refl _
  · rename_i more; rw [ite_eq_right more]
    exact Nat.le_of_lt (Compose.Expressions.model_fixed_advances text after "," false bound (by decide) present)

theorem readAggregateValues_iff {g : Mixed.Grammar text α} {check : Component α → Option β} {n p out}
    (bound : p ≤ text.length + 1) :
    readAggregateValues g check n p = some out ↔ AggregateValuesAt g check n p out := by
  induction n generalizing p out with
  | zero =>
    constructor
    · intro found
      unfold readAggregateValues at found
      split at found
      · contradiction
      · rename_i present; cases found; exact .done present
    · rintro ⟨present⟩
      exact ite_eq_right present
  | succ n ih =>
    constructor
    · intro found
      unfold readAggregateValues at found
      split at found
      · contradiction
      · rename_i present
        obtain ⟨v, reading, rest⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨b, checked, rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨tail, later, final⟩ := Option.bind_eq_some_iff.mp rest
        cases final
        have parsed := (g.recognizes bound).mp reading
        exact .next present parsed checked ((ih (aggregateNext_bound _ _ _ (g.bounds bound parsed).2)).mp later)
    · intro parsed
      cases parsed with
      | @next _ _ v b tail present reading checked later =>
        have nextBound := aggregateNext_bound text v.after n (g.bounds bound reading).2
        simp only [readAggregateValues, present, ↓reduceIte, (g.recognizes bound).mpr reading,
          Option.bind_eq_bind, Option.bind_some, checked, (ih nextBound).mpr later, pure]

theorem AggregateValuesAt.length {g : Mixed.Grammar text α} {check : Component α → Option β} {n p out}
    (source : AggregateValuesAt g check n p out) : out.rows.length = n := by
  induction source with
  | done => rfl
  | next _ _ _ _ ih => exact congrArg Nat.succ ih

/-- Recover the original component order, each successful component check and
the exact enclosing extent, including the empty suffix of a partial fill. -/
theorem AggregateValuesAt.extent {g : Mixed.Grammar text α} {check : Component α → Option β} {n p out}
    (source : AggregateValuesAt g check n p out) (bound : p ≤ text.length + 1) :
    p ≤ out.after ∧ out.after ≤ text.length + 1 ∧
      (∀ row ∈ out.rows, p ≤ row.1.start ∧ row.1.start < row.1.parsed.after ∧ row.1.parsed.after ≤ out.after ∧
        g.At row.1.start row.1.parsed ∧ check row.1 = some row.2) ∧
      (out.rows.map Prod.fst).Pairwise (fun a b => a.parsed.after ≤ b.start) := by
  induction source with
  | done =>
    refine ⟨Nat.le_refl _, bound, ?_, List.Pairwise.nil⟩
    intro row listed
    cases listed
  | @next n p v b tail _ parsed checked later ih =>
    have operand := g.bounds bound parsed
    have comma := aggregateNext_progress operand.2 later.positive
    obtain ⟨endCursor, finalBound, members, ordered⟩ := ih (aggregateNext_bound _ _ _ operand.2)
    have toNext := Nat.le_trans (Nat.le_of_lt operand.1) comma
    refine ⟨Nat.le_trans toNext endCursor, finalBound, ?_, List.pairwise_cons.mpr ⟨?_, ordered⟩⟩
    · intro row member
      rcases List.mem_cons.mp member with rfl | old
      · exact ⟨Nat.le_refl _, operand.1, Nat.le_trans comma endCursor, parsed, checked⟩
      · obtain ⟨afterComma, rest⟩ := members row old
        exact ⟨Nat.le_trans toNext afterComma, rest⟩
    · intro c listed
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp listed
      exact Nat.le_trans comma (members row member).1

theorem AggregateValuesAt.components {file : OriginalFile} {g : Mixed.Grammar file.prefixBytes α}
    {check : Component α → Option β} {n p out} {span : ApplicationUnits.Span}
    (source : AggregateValuesAt g check n p out) (bound : p ≤ file.prefixBytes.length + 1)
    (starts : span.first < p) (ends : out.after ≤ span.after) :
    ComponentsAt (file := file) span g (out.rows.map Prod.fst) := by
  obtain ⟨_, _, members, ordered⟩ := source.extent bound
  refine ⟨?_, ordered⟩
  intro c member
  obtain ⟨row, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨first, advances, last, parsed, _⟩ := members row listed
  exact ⟨⟨Nat.lt_of_lt_of_le starts first, Nat.le_trans (Nat.le_of_lt advances) (Nat.le_trans last ends),
    Nat.le_trans last ends⟩, parsed⟩

end Silver.ScalarFunctions.Initializers
