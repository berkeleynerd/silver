module

public import Silver.LocalInputSourceEvent
public import Silver.ComposeLexical

@[expose] public section

namespace Silver.LocalInput.Scanner.Native

set_option maxHeartbeats 700000
set_option maxRecDepth 10000

open Guarded

structure Sized where
  position : Nat
  matched : Bool
  length : Nat

/-- The four executable calls have the preconditions and postconditions
of Silver_Output_Lexical. Failed matches leave both returned cursors and
the returned length unspecified apart from their declared bounds. -/
structure Library where
  helpers : Guarded.Expressions.Calls
  token : Source → Nat → String → Bool → Bool
  source : Compose.Lexical.InterpretedSource helpers token
  skip : Source → Nat → Nat
  name : Source → Nat → Nat × Bool
  capacity : Source → Nat → DecimalResult
  sized : Source → Nat → Sized
  trivia : ∀ t, Names.ValidText t → ∀ i, 1 ≤ i → i ≤ t.length + 1 →
    skip t i = helpers.base.primitive.trivia t i
  identifier : ∀ t, Names.ValidText t → ∀ i, 1 ≤ i → i ≤ t.length + 1 →
    (1 ≤ (name t i).1 ∧ (name t i).1 ≤ t.length + 1) ∧
    (name t i).2 = decide (helpers.base.identifier.finish t i ≠ 0) ∧
    ((name t i).2 = true → (name t i).1 = helpers.base.identifier.finish t i)
  decimal : ∀ t, Names.ValidText t → ∀ i, 1 ≤ i → i ≤ t.length + 1 →
    capacity t i = helpers.decimal t i
  literal : ∀ t, Names.ValidText t → ∀ i, 1 ≤ i → i ≤ t.length + 1 →
    let r := sized t i
    (1 ≤ r.position ∧ r.position ≤ t.length + 1) ∧
    r.matched = decide (i ≤ t.length ∧ Cursor.byteAt t i = 34 ∧
      helpers.base.output.literal t (i+1) ≠ 0) ∧
    (r.matched = true → r.position = helpers.base.output.literal t (i+1) ∧
      r.length = helpers.length t (i+1))

def modelSized (text : Source) (i : Nat) : Sized :=
  if i ≤ text.length ∧ Cursor.byteAt text i = 34 ∧ Output.literalEnd text (i+1) ≠ 0 then
    ⟨Output.literalEnd text (i+1), true, literalLength text (i+1)⟩
  else ⟨i, false, 0⟩

def concrete : Library where
  helpers := Guarded.Expressions.modelCalls
  token := Compose.fixedAt
  source := Compose.Lexical.model_interpreted
  skip := Cursor.triviaPosition
  name := Names.modelCalls.matchIdentifier
  capacity := decimalAt
  sized := modelSized
  trivia _ _ _ _ _ := rfl
  identifier := Names.model_interpreted.identifierMatch
  decimal _ _ _ _ _ := rfl
  literal := by
    intro t _ i low high
    change (1 ≤ (modelSized t i).position ∧ (modelSized t i).position ≤ t.length + 1) ∧
      (modelSized t i).matched = decide (i ≤ t.length ∧ Cursor.byteAt t i = 34 ∧
        Output.literalEnd t (i+1) ≠ 0) ∧
      ((modelSized t i).matched = true → (modelSized t i).position = Output.literalEnd t (i+1) ∧
        (modelSized t i).length = literalLength t (i+1))
    by_cases ok : i ≤ t.length ∧ Cursor.byteAt t i = 34 ∧ Output.literalEnd t (i+1) ≠ 0
    · have bound := Output.literalEnd_bounds _ _ ok.2.2
      rw [modelSized, ite_eq_left ok]
      exact ⟨⟨Nat.zero_lt_of_lt bound.1, bound.2⟩, (decide_eq_true ok).symm, fun _ => ⟨rfl, rfl⟩⟩
    · simp [modelSized, ok, low, high]

theorem Library.meaning (c : Library) : Compose.Lexical.Meaning (Compose.Lexical.primitives c.helpers c.token) := Compose.Lexical.interpreted_primitives c.helpers c.token c.source

def skip (c : Library) (t : Source) (i : Nat) : Nat :=
  if 1 ≤ i ∧ i ≤ t.length + 1 then c.skip t i else 0

theorem skip_eq (c : Library) {t : Source} (valid : Names.ValidText t) (i : Nat) :
    skip c t i = next t i := by
  unfold skip next
  split
  · rename_i ok
    exact (c.trivia t valid i ok.1 ok.2).trans (c.meaning.trivia t valid.1 valid.2 i ok.1 ok.2)
  · rfl

def capture (c : Library) (t : Source) (i : Nat) : Span :=
  let first := skip c t i
  if first = 0 then {} else
  let matched := c.name t first
  if matched.2 then ⟨first, matched.1⟩ else {}

theorem capture_eq (c : Library) {t : Source} (valid : Names.ValidText t) (i : Nat) :
    capture c t i = identifier t i := by
  simp only [capture, skip_eq c valid, identifier]
  split
  · rfl
  · rename_i ok
    have low := Nat.pos_of_ne_zero ok
    have high := (next_bounds ok).2.2
    have matchId := c.identifier t valid _ low high
    have id : c.helpers.base.identifier.finish t (next t i) = Named.identifierEnd t (next t i) :=
      c.meaning.identifier t valid.1 valid.2 _ low high
    rw [id] at matchId
    have p := matchId.2.1
    cases success : (c.name t (next t i)).2
    · rw [success, eq_comm, decide_eq_false_iff_not] at p
      simp only [Bool.false_eq_true, p, ↓reduceIte]
    · rw [success, eq_comm, decide_eq_true_eq] at p
      simp only [ite_eq_left p, matchId.2.2 success, ↓reduceIte]

def word (c : Library) (t : Source) (n : Span) (tok : Token) : Bool :=
  decide (n.Valid t) && c.helpers.base.identifier.name t n.first n.after tok.bytes

theorem word_eq (c : Library) {t : Source} (valid : Names.ValidText t) (n : Span) (tok : Token) :
    word c t n tok = isWord t n tok := by
  by_cases live : n.Valid t
  · have nonempty : 0 < tok.bytes.length := by
      rw [Token.bytes, List.length_map]; exact tok.legal.1
    have small : tok.bytes.length ≤ maxSourceLength := by
      rw [Token.bytes, List.length_map]; exact Nat.le_trans tok.legal.2 (by decide)
    have names := Compose.Lexical.interpreted_identifier_equations c.helpers c.token c.source
    unfold word isWord
    rw [names.name t valid.1 valid.2 _ _ _ live.1 live.2.1 live.2.2 nonempty small]
  · simp [word, isWord, live]

def consume (c : Library) (t : Source) (i : Nat) (tok : Token) : Nat :=
  let p := skip c t i
  if p = 0 then 0 else
  if c.helpers.base.letter (tok.bytes.headD 0) then
    let n := capture c t p
    if word c t n tok then n.after else 0
  else if sliceMatches t p tok then p + tok.bytes.length else 0

theorem consume_eq (c : Library) {t : Source} (valid : Names.ValidText t) (i : Nat) (tok : Token) :
    consume c t i tok = take t i tok := by
  have letter : c.helpers.base.letter (tok.bytes.headD 0) = tok.word :=
    (c.source.letter _).trans (Arguments.Expressions.letter_denotation _ _)
  simp only [consume, skip_eq c valid, letter, capture_eq c valid, word_eq c valid, take]

def numeric (c : Library) (t : Source) (i : Nat) : DecimalResult :=
  let p := skip c t i
  if p = 0 then invalidDecimal else c.capacity t p

theorem numeric_eq (c : Library) {t : Source} (valid : Names.ValidText t) (i : Nat) :
    numeric c t i = number t i := by
  simp only [numeric, number, skip_eq c valid]
  split
  · rfl
  · rename_i ok
    have low := Nat.pos_of_ne_zero ok
    have high := (next_bounds ok).2.2
    exact (c.decimal t valid _ low high).trans (c.meaning.decimal t valid.1 valid.2 _ low high)

def sizedLiteral (c : Library) (t : Source) (i : Nat) : DecimalResult :=
  let first := skip c t i
  if first = 0 then invalidDecimal else
  let r := c.sized t first
  if r.matched then ⟨r.position, r.length⟩ else invalidDecimal

theorem sizedLiteral_eq (c : Library) {t : Source} (valid : Names.ValidText t) (i : Nat) :
    sizedLiteral c t i = literal t i := by
  simp only [sizedLiteral, literal, skip_eq c valid]
  split
  · rfl
  · rename_i ok
    have low := Nat.pos_of_ne_zero ok
    have high := (next_bounds ok).2.2
    have h := c.literal t valid _ low high
    dsimp only at h
    by_cases inside : next t i ≤ t.length
    · have endEq : c.helpers.base.output.literal t (next t i + 1) =
          Output.literalEnd t (next t i + 1) :=
        c.meaning.literal t valid.1 valid.2 _ (by omega) (by omega)
      have lengthEq : c.helpers.length t (next t i + 1) = literalLength t (next t i + 1) :=
        c.meaning.length t valid.1 valid.2 _ (by omega) (by omega)
      rw [endEq, lengthEq] at h
      split
      · rename_i yes
        have condition := h.2.1.symm.trans yes
        rw [ite_eq_left (of_decide_eq_true condition), (h.2.2 yes).1, (h.2.2 yes).2]
      · rename_i no
        rw [ite_eq_right (fun condition => no (h.2.1.trans (decide_eq_true condition)))]
    · have no : (c.sized t (next t i)).matched = false := by
        simpa only [inside, false_and, decide_false] using h.2.1
      simp [no, inside]

def equivalent (c : Library) (t : Source) (a b : Span) : Bool :=
  decide (a.Valid t) && decide (b.Valid t) &&
    c.helpers.base.identifier.equal t a.first a.after b.first b.after

theorem equivalent_eq (c : Library) {t : Source} (valid : Names.ValidText t) (a b : Span) :
    equivalent c t a b = same t a b := by
  by_cases left : a.Valid t
  · by_cases right : b.Valid t
    · have eq : c.helpers.base.identifier.equal t a.first a.after b.first b.after =
          Named.equalName t a.first a.after b.first b.after :=
        c.meaning.equal t valid.1 valid.2 _ _ _ _ left.1 left.2.1 left.2.2 right.1 right.2.1 right.2.2
      rw [equivalent, same, eq]
    · simp [equivalent, same, right]
  · simp [equivalent, same, left]

def allowed (c : Library) (t : Source) (n : Span) : Bool :=
  decide (n.Valid t) && !c.helpers.base.identifier.forbidden t n.first n.after

theorem allowed_eq (c : Library) {t : Source} (valid : Names.ValidText t) (n : Span) :
    allowed c t n = (decide (n.Valid t) && !Named.forbiddenName t n.first n.after) := by
  by_cases legal : n.Valid t
  · have eq : c.helpers.base.identifier.forbidden t n.first n.after =
        Named.forbiddenName t n.first n.after :=
      c.meaning.forbidden t valid.1 valid.2 _ _ legal.1 legal.2.1 legal.2.2
    rw [allowed, eq]
  · simp [allowed, legal]

structure Leaves where
  skip : Nat → Nat
  name : Nat → Span
  isWord : Span → Token → Bool
  take : Nat → Token → Nat
  number : Nat → DecimalResult
  literal : Nat → DecimalResult
  equivalent : Span → Span → Bool
  allowed : Span → Bool

def native (c : Library) (t : Source) : Leaves :=
  ⟨skip c t, capture c t, word c t, consume c t, numeric c t, sizedLiteral c t,
    equivalent c t, allowed c t⟩

def standard (t : Source) : Leaves :=
  ⟨next t, identifier t, isWord t, take t, number t, literal t, same t,
    fun n => decide (n.Valid t) && !Named.forbiddenName t n.first n.after⟩

theorem leaves_eq (c : Library) {t : Source} (valid : Names.ValidText t) :
    native c t = standard t := by
  unfold native standard
  rw [funext (skip_eq c valid), funext (capture_eq c valid),
      funext (fun n => funext (word_eq c valid n)),
      funext (fun p => funext (consume_eq c valid p)),
      funext (numeric_eq c valid), funext (sizedLiteral_eq c valid),
      funext (fun a => funext (equivalent_eq c valid a)), funext (allowed_eq c valid)]

end Silver.LocalInput.Scanner.Native
