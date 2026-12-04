module

public import Silver.ScalarPrecedenceProductions

@[expose] public section

namespace Silver.ScalarExpression.Precedence

def SourceBounds (text : Source) (Syntax : Nat → Parsed → Prop) : Prop :=
  ∀ position value, position ≤ text.length + 1 → Syntax position value →
    position < value.after ∧ value.after ≤ text.length + 1

def ReaderSound (text : Source) (reader : Nat → Option Parsed) (Syntax : Nat → Parsed → Prop) : Prop :=
  ∀ position value, position ≤ text.length + 1 → reader position = some value → Syntax position value

/-- The lower bound permits group and subscript induction on the caller's
remaining source. All later primaries read by either tail lie within it. -/
def ReaderComplete (text : Source) (lower : Nat) (reader : Nat → Option Parsed)
    (Syntax : Nat → Parsed → Prop) : Prop :=
  ∀ position value, lower ≤ position → position ≤ text.length + 1 → Syntax position value → reader position = some value

theorem PrimaryAt.bounds {text Atom Group} (atom : SourceBounds text Atom) (group : SourceBounds text Group) :
    SourceBounds text (PrimaryAt text Atom Group) := by
  intro position value pos reading
  cases reading with
  | atom _ source => exact atom _ _ pos source
  | grouped openAt inner closeAt =>
    obtain ⟨openEq, opened⟩ := symbolAt_iff.mp openAt
    obtain ⟨closeEq, closed⟩ := symbolAt_iff.mp closeAt
    have openBounds := symbol_bounds pos (openEq ▸ opened)
    rw [openEq] at openBounds
    have innerBounds := group _ _ openBounds.2 inner
    have closeBounds := symbol_bounds innerBounds.2 (closeEq ▸ closed)
    rw [closeEq] at closeBounds
    dsimp only
    omega

theorem readPrimary_sound {text readAtom readGroup Atom Group}
    (atom : ReaderSound text readAtom Atom) (group : ReaderSound text readGroup Group) :
    ReaderSound text (readPrimary text readAtom readGroup) (PrimaryAt text Atom Group) := by
  intro position value bounded result
  unfold readPrimary at result
  dsimp only at result
  split at result
  · exact .atom (symbol_absent.mp (by assumption)) (atom _ _ bounded result)
  · rename_i opened
    obtain ⟨inner, found, result⟩ := Option.bind_eq_some_iff.mp result
    split at result
    · cases result
    · rename_i closed
      cases result
      exact .grouped (symbolAt_iff.mpr ⟨rfl, opened⟩)
        (group _ _ (symbol_bounds bounded opened).2 found) (symbolAt_iff.mpr ⟨rfl, closed⟩)

theorem PrimaryAt.complete {text lower readAtom readGroup Atom Group}
    (atom : ReaderComplete text lower readAtom Atom) (group : ReaderComplete text (lower + 1) readGroup Group) :
    ReaderComplete text lower (readPrimary text readAtom readGroup) (PrimaryAt text Atom Group) := by
  intro position value start bounded source
  cases source with
  | atom noOpen leaf =>
    simp only [readPrimary, symbol_absent.mpr noOpen, ↓reduceIte, atom _ _ start bounded leaf]
  | grouped openAt inner closeAt =>
    obtain ⟨openEq, opened⟩ := symbolAt_iff.mp openAt
    obtain ⟨closeEq, closed⟩ := symbolAt_iff.mp closeAt
    have openBounds := symbol_bounds bounded (openEq ▸ opened)
    rw [openEq] at openBounds
    simp only [readPrimary, openEq, opened, ↓reduceIte, group _ _ (by omega) openBounds.2 inner]
    dsimp only [Bind.bind, Option.bind]
    simp only [closeEq, closed, ↓reduceIte]

theorem FactorAt.bounds {text Primary} (primary : SourceBounds text Primary) :
    SourceBounds text (FactorAt text Primary) := by
  intro position value pos reading
  cases reading with
  | primary _ source => exact primary _ _ pos source
  | absolute key source =>
    have start := skip_bounds text _ pos
    have token := key.bounds
    have operand := primary _ _ token.2 source
    dsimp only
    omega

theorem readFactor_sound {text reader Primary} (primary : ReaderSound text reader Primary) :
    ReaderSound text (readFactor text reader) (FactorAt text Primary) := by
  intro position value bound result
  unfold readFactor at result
  dsimp only at result
  split at result
  · exact .primary (wordAfter_absent.mp (by assumption)) (primary _ _ bound result)
  · rename_i marked
    obtain ⟨_, operand, rfl⟩ := Option.map_eq_some_iff.mp result
    have keyword := wordAfter_sound marked
    exact .absolute keyword (primary _ _ keyword.bounds.2 operand)

theorem FactorAt.complete {text lower reader Primary} (primary : ReaderComplete text lower reader Primary) :
    ReaderComplete text lower (readFactor text reader) (FactorAt text Primary) := by
  intro position value start bounded source
  cases source with
  | primary notKeyword reading =>
    simp only [readFactor, wordAfter_absent.mpr notKeyword, ↓reduceIte, primary _ _ start bounded reading]
  | absolute keyword operand =>
    have after := keyword.bounds
    have first := skip_bounds text _ bounded
    simp only [readFactor, keyword.complete, show _ ≠ 0 from Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) after.1),
      ↓reduceIte, primary _ _ (by omega) after.2 operand, Option.map_some]

theorem TermAt.bounds {text Primary} (primary : SourceBounds text Primary) :
    SourceBounds text (TermAt text Primary) := by
  intro position value bounded reading
  cases reading with
  | term head tail =>
    have first := FactorAt.bounds primary _ _ bounded head
    have rest := tail.bounds (FactorAt.bounds primary) first.2
    omega

theorem readTerm_sound {text reader Primary} (primary : ReaderSound text reader Primary) :
    ReaderSound text (readTerm text reader) (TermAt text Primary) := by
  intro position value bounded result
  obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp result
  exact .term (readFactor_sound primary _ _ bounded first) (readTail_sound (readFactor_sound primary) rest)

theorem TermAt.complete {text lower reader Primary}
    (complete : ReaderComplete text lower reader Primary) (bounds : SourceBounds text Primary) :
    ReaderComplete text lower (readTerm text reader) (TermAt text Primary) := by
  intro position value start bounded source
  cases source with
  | term head tail =>
    have first := FactorAt.bounds bounds _ _ bounded head
    simp only [readTerm, FactorAt.complete complete _ _ start bounded head, Option.bind_some]
    exact tail.complete (FactorAt.complete complete) (FactorAt.bounds bounds) (by omega) first.2

theorem directMinimum_iff {text position} (bounded : position ≤ text.length + 1) :
    DirectMinimumAt text position ↔
      (ScalarLiteral.read text position).after ≠ 0 ∧
      (ScalarLiteral.read text position).value = ScalarLiteral.maxMagnitude ∧
      operatorAfter text (skip text (ScalarLiteral.read text position).after) .multiplying = 0 := by
  constructor
  · rintro ⟨finish, literalAt, noProduct⟩
    have bounds := ScalarLiteral.integer_bounds literalAt
    rw [ScalarLiteral.read_complete literalAt]
    exact ⟨by dsimp only; omega, rfl, operatorAfter_absent.mpr noProduct⟩
  · rintro ⟨after, limit, stopped⟩
    have literalAt := ScalarLiteral.read_sound bounded after
    rw [limit] at literalAt
    exact ⟨_, literalAt, operatorAfter_absent.mp stopped⟩

theorem SignedTermAt.bounds {text Primary} (primary : SourceBounds text Primary) (allowSign : Bool) :
    SourceBounds text (SignedTermAt text Primary allowSign) := by
  intro position value bounded reading
  have first := skip_bounds text _ bounded
  cases reading with
  | ordinary _ _ _ term =>
    have operand := TermAt.bounds primary _ _ first.2 term
    omega
  | minimum _ within _ number _ =>
    have start := skip_bounds text (skip text position + 1) (by omega)
    have operand := ScalarLiteral.integer_bounds number
    dsimp only
    omega
  | signed _ within _ _ term =>
    have start := skip_bounds text (skip text position + 1) (by omega)
    have operand := TermAt.bounds primary _ _ start.2 term
    dsimp only [unary]
    omega

theorem readSignedTerm_sound {text reader Primary} (primary : ReaderSound text reader Primary)
    (allowSign : Bool) : ReaderSound text (fun p => readSignedTerm text reader p allowSign)
      (SignedTermAt text Primary allowSign) := by
  intro position value bounded result
  have first := skip_bounds text position bounded
  unfold readSignedTerm at result
  dsimp only at result
  split at result
  · cases result
  · rename_i valid
    split at result
    · exact .ordinary (by omega) (by omega) (by assumption) (readTerm_sound primary _ _ first.2 result)
    · rename_i hasSign
      split at result
      · cases result
      · rename_i permitted
        have allowed : allowSign = true := by cases allowSign <;> simp_all
        subst allowSign
        have start := skip_bounds text (skip text position + 1) (by omega)
        split at result
        · rename_i exceptional
          obtain ⟨_, rfl⟩ := literal_result result
          have number := ScalarLiteral.read_sound start.2 exceptional.2.1
          rw [exceptional.2.2.1] at number ⊢
          exact .minimum (by omega) (by omega) exceptional.1 number (operatorAfter_absent.mp exceptional.2.2.2)
        · rename_i ordinary
          obtain ⟨_, term, rfl⟩ := Option.map_eq_some_iff.mp result
          exact .signed (by omega) (by omega) (Classical.not_not.mp hasSign)
            (fun yes => ordinary ⟨yes.1, (directMinimum_iff start.2).mp yes.2⟩)
            (readTerm_sound primary _ _ start.2 term)

theorem SignedTermAt.complete {text lower reader Primary}
    (complete : ReaderComplete text lower reader Primary) (bounds : SourceBounds text Primary) (allowSign : Bool) :
    ReaderComplete text lower (fun p => readSignedTerm text reader p allowSign) (SignedTermAt text Primary allowSign) := by
  intro position value initial bounded source
  have first := skip_bounds text _ bounded
  cases source with
  | ordinary nonzero within noSign term =>
    simp only [readSignedTerm, nonzero, Nat.not_lt.mpr within, or_self, noSign, not_false_eq_true, ↓reduceIte,
      TermAt.complete complete bounds _ _ (by omega) first.2 term]
  | minimum nonzero within minus number noProduct =>
    have hasSign : AtLevel text (skip text position) .adding := Or.inr minus
    have numBounds := ScalarLiteral.integer_bounds number
    simp only [readSignedTerm, nonzero, Nat.not_lt.mpr within, or_self, hasSign, not_true_eq_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, minus, ScalarLiteral.read_complete number, literal,
      show _ ≠ 0 from Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) numBounds.1),
      operatorAfter_absent.mpr noProduct, and_self]
    have finishNonzero := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) numBounds.1)
    simp [finishNonzero]
  | signed nonzero within hasSign ordinary term =>
    have start := skip_bounds text (skip text position + 1) (by omega)
    have noException : ¬ (Cursor.byteAt text (skip text position) = 45 ∧
        (ScalarLiteral.read text (skip text (skip text position + 1))).after ≠ 0 ∧
        (ScalarLiteral.read text (skip text (skip text position + 1))).value = ScalarLiteral.maxMagnitude ∧
        operatorAfter text (skip text (ScalarLiteral.read text (skip text (skip text position + 1))).after) .multiplying = 0) := by
      rintro ⟨negative, direct⟩
      exact ordinary ⟨negative, (directMinimum_iff start.2).mpr direct⟩
    simp only [readSignedTerm, nonzero, Nat.not_lt.mpr within, or_self, hasSign, not_true_eq_false, Bool.not_true,
      Bool.false_eq_true, noException, ↓reduceIte, TermAt.complete complete bounds _ _ (by omega) start.2 term,
      Option.map_some]

theorem ExpressionAt.bounds {text Primary} (primary : SourceBounds text Primary) (allowSign : Bool) :
    SourceBounds text (ExpressionAt text Primary allowSign) := by
  intro position value bounded reading
  cases reading with
  | expression head tail =>
    have first := SignedTermAt.bounds primary _ _ _ bounded head
    have rest := tail.bounds (TermAt.bounds primary) first.2
    omega

theorem readExpression_sound {text reader Primary} (primary : ReaderSound text reader Primary) (allowSign : Bool) :
    ReaderSound text (fun p => readExpression text reader p allowSign) (ExpressionAt text Primary allowSign) := by
  intro position value bounded result
  obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp result
  exact .expression (readSignedTerm_sound primary _ _ _ bounded first) (readTail_sound (readTerm_sound primary) rest)

theorem ExpressionAt.complete {text lower reader Primary}
    (complete : ReaderComplete text lower reader Primary) (bounds : SourceBounds text Primary) (allowSign : Bool) :
    ReaderComplete text lower (fun p => readExpression text reader p allowSign) (ExpressionAt text Primary allowSign) := by
  intro position value start bounded source
  cases source with
  | expression head tail =>
    have first := SignedTermAt.bounds bounds _ _ _ bounded head
    simp only [readExpression, SignedTermAt.complete complete bounds _ _ _ start bounded head, Option.bind_some]
    exact tail.complete (TermAt.complete complete bounds) (TermAt.bounds bounds) (by omega) first.2

theorem readPrimary_bounds {text readAtom readGroup}
    (atom : SourceBounds text (fun p v => readAtom p = some v))
    (group : SourceBounds text (fun p v => readGroup p = some v)) :
    SourceBounds text (fun p v => readPrimary text readAtom readGroup p = some v) := by
  intro p v bounded found
  apply PrimaryAt.bounds atom group p v bounded
  exact readPrimary_sound (fun _ _ _ h => h) (fun _ _ _ h => h) p v bounded found

theorem readExpression_bounds {text reader}
    (primary : SourceBounds text (fun p v => reader p = some v)) (allowSign : Bool) :
    SourceBounds text (fun p v => readExpression text reader p allowSign = some v) := by
  intro p v bounded found
  apply ExpressionAt.bounds primary allowSign p v bounded
  exact readExpression_sound (fun _ _ _ h => h) allowSign p v bounded found

theorem ExpressionAt.start {text Primary allowSign position value}
    (source : ExpressionAt text Primary allowSign position value) :
    skip text position ≠ 0 ∧ skip text position ≤ text.length := by
  cases source with
  | expression head _ => cases head <;> exact ⟨by assumption, by assumption⟩

end Silver.ScalarExpression.Precedence
