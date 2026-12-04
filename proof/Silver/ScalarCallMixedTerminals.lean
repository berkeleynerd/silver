module

public import Silver.ScalarCallMixedExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed

/-- The original bytes of a token, including the Ada identifier boundary
when the spelling is a keyword. The final cursor is before trailing trivia. -/
def SpellingAt (text : Source) (p : Nat) (spelling : String) (word : Bool) (after : Nat) : Prop :=
  PunctuationAt text p spelling after ∧
    (word = false ∨ text.length < after ∨ identifierCharacter (Cursor.byteAt text after) = false)

theorem spelling_iff {text : Source} {p after : Nat} {spelling : String} {word : Bool} (nonempty : 0 < spelling.toList.length) :
    SpellingAt text p spelling word after ↔ Compose.fixedAfter text p spelling word = after ∧ after ≠ 0 := by
  cases word with
  | false => simpa [SpellingAt] using (punctuation_iff (text := text) (position := p) (after := after) nonempty)
  | true =>
    unfold SpellingAt PunctuationAt Compose.fixedAfter Compose.fixedAt
    dsimp only
    by_cases zero : p = 0
    · simp only [zero, ↓reduceIte, ne_eq, not_true_eq_false, false_and, false_iff]
      rintro ⟨rfl, h⟩
      contradiction
    · simp only [zero, ↓reduceIte, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, Bool.not_eq_true', Bool.true_eq_false, false_or, List.length_map]
      split
      · rename_i matched
        obtain ⟨⟨fits, bytes⟩, boundary⟩ := matched
        constructor
        · rintro ⟨⟨_, _, _, rfl⟩, _⟩
          exact ⟨rfl, by omega⟩
        · rintro ⟨rfl, _⟩
          exact ⟨⟨zero, fits, bytes, rfl⟩, boundary⟩
      · rename_i missing
        constructor
        · rintro ⟨⟨_, fits, bytes, rfl⟩, boundary⟩
          exact False.elim (missing ⟨⟨fits, bytes⟩, boundary⟩)
        · rintro ⟨rfl, impossible⟩
          contradiction

def terminal (text : Source) (spelling : String) (word : Bool) (value : σ) (nonempty : 0 < spelling.toList.length) :
    OperatorGrammar text σ where
  read := fun p =>
    let after := Compose.fixedAfter text p spelling word
    if after = 0 then none else some (after, value)
  At := fun p after v => SpellingAt text p spelling word after ∧ v = value
  recognizes := by
    intro p after op _
    dsimp only
    constructor
    · intro read
      split at read
      · contradiction
      · cases read
        exact ⟨(spelling_iff nonempty).mpr ⟨rfl, by assumption⟩, rfl⟩
    · rintro ⟨source, rfl⟩
      obtain ⟨found, nz⟩ := (spelling_iff nonempty).mp source
      simp only [found, nz, ↓reduceIte]
  bounds := by
    rintro p after op bounded ⟨source, _⟩
    obtain ⟨found, nz⟩ := (spelling_iff nonempty).mp source
    have advances := Compose.Expressions.model_fixed_advances text p spelling word bounded nonempty (found ▸ nz)
    have limit := Compose.Expressions.model_fixed_valid text p spelling word bounded
    exact found ▸ And.intro advances limit

def followed {text : Source} (first : OperatorGrammar text α) (second : OperatorGrammar text β) : OperatorGrammar text β where
  read := fun p => (first.read p).bind fun token => second.read token.1
  At := fun p after b => ∃ next a, first.At p next a ∧ second.At next after b
  recognizes := by
    intro p after b bounded
    constructor
    · intro read
      obtain ⟨⟨next, a⟩, found, rest⟩ := Option.bind_eq_some_iff.mp read
      have original := (first.recognizes bounded).mp found
      exact ⟨next, a, original, (second.recognizes (first.bounds bounded original).2).mp rest⟩
    · rintro ⟨next, a, one, two⟩
      exact Option.bind_eq_some_iff.mpr ⟨(next, a), (first.recognizes bounded).mpr one,
        (second.recognizes (first.bounds bounded one).2).mpr two⟩
  bounds := by
    rintro p after b bounded ⟨next, a, one, two⟩
    have firstBounds := first.bounds bounded one
    have secondBounds := second.bounds firstBounds.2 two
    exact ⟨Nat.lt_trans firstBounds.1 secondBounds.1, secondBounds.2⟩

def firstOf {text : Source} (left right : OperatorGrammar text σ) : OperatorGrammar text σ where
  read := fun p => (left.read p).orElse (fun _ => right.read p)
  At := fun p after op => left.At p after op ∨ ((¬ ∃ finish tag, left.At p finish tag) ∧ right.At p after op)
  recognizes := by
    intro p after op bounded
    cases branch : left.read p with
    | none =>
      have missing := (left.absent_iff bounded).mp branch
      change right.read p = some (after, op) ↔ _
      constructor
      · exact fun read => Or.inr ⟨missing, (right.recognizes bounded).mp read⟩
      · rintro (found | ⟨_, found⟩)
        · exact False.elim (missing ⟨_, _, found⟩)
        · exact (right.recognizes bounded).mpr found
    | some token =>
      have selected := (left.recognizes bounded).mp (show left.read p = some (token.1, token.2) from branch)
      change (some token = some (after, op)) ↔ _
      constructor
      · exact fun read => Or.inl ((left.recognizes bounded).mp (branch.trans read))
      · rintro (found | ⟨missing, _⟩)
        · exact branch.symm.trans ((left.recognizes bounded).mpr found)
        · exact False.elim (missing ⟨_, _, selected⟩)
  bounds := by
    intro p after op bounded source
    rcases source with one | ⟨_, two⟩
    · exact left.bounds bounded one
    · exact right.bounds bounded two

def comparisons (text : Source) : OperatorGrammar text Predicate.Comparison :=
  firstOf (terminal text "/=" false .ne (by decide))
    (firstOf (terminal text "<=" false .le (by decide))
    (firstOf (terminal text ">=" false .ge (by decide))
    (firstOf (terminal text "=" false .eq (by decide))
    (firstOf (terminal text "<" false .lt (by decide)) (terminal text ">" false .gt (by decide))))))

def logical (text : Source) : OperatorGrammar text Predicate.ChainKind :=
  let and := terminal text "and" true Predicate.ChainKind.eagerAnd (by decide)
  let or := terminal text "or" true Predicate.ChainKind.eagerOr (by decide)
  firstOf (followed and (terminal text "then" true .shortAnd (by decide)))
    (firstOf and (firstOf (followed or (terminal text "else" true .shortOr (by decide)))
      (firstOf or (terminal text "xor" true .eagerXor (by decide)))))

theorem comparisons_eq (text : Source) (p : Nat) :
    (comparisons text).read p =
      let selected := Predicate.comparisonAt text p
      if selected.after = 0 then none else some (selected.after, selected.operator) := by
  simp only [comparisons, firstOf, terminal, Predicate.comparisonAt]
  split <;> simp_all
  all_goals repeat' first | rfl | split <;> simp_all

theorem logical_eq (text : Source) (p : Nat) :
    (logical text).read p = (Predicate.chainOperator text p).map (fun op => (Predicate.chainAfter text p op, op)) := by
  simp only [logical, firstOf, terminal, followed, Predicate.chainOperator, Predicate.chainAfter]
  split <;> simp_all
  all_goals repeat' first | rfl | split <;> simp_all

end Silver.ScalarFunctions.Occurrence.Mixed
