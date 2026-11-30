module

public import Silver.ScalarCallMixedOperators

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open ScalarExpression (skip skip_bounds symbol symbol_bounds SymbolAt symbolAt_iff)
open ScalarExpression.Precedence (Level TokenAt operatorAfter WordAt wordAfter)

def integerOperator (text : Source) (p after : Nat) : BinaryOperator :=
  match Cursor.byteAt text p with
  | 43 => .add
  | 45 => .subtract
  | 42 => .multiply
  | 47 => .divide
  | _ => if Named.nameIs text p after ("mod".toList.map Char.toNat) then .modulo else .remainder

/-- A complete operator token includes trivia skipping, level selection and
whole-keyword recognition. In particular the slash of /= cannot enter a product. -/
def integerOperators (text : Source) (level : Level) : OperatorGrammar text BinaryOperator where
  read := fun p =>
    let first := skip text p
    let after := operatorAfter text first level
    if after = 0 then none else some (after, integerOperator text first after)
  At := fun p after op => TokenAt text (skip text p) level after ∧ op = integerOperator text (skip text p) after
  recognizes := by
    intro p after op _
    dsimp only
    constructor
    · intro parsed
      split at parsed
      · contradiction
      · cases parsed
        exact ⟨ScalarExpression.Precedence.operatorAfter_sound (by assumption), rfl⟩
    · rintro ⟨token, rfl⟩
      have extent := ScalarExpression.binaryToken_bounds token.terminal
      simp only [token.complete, show after ≠ 0 by omega, ↓reduceIte]
  bounds := by
    rintro p after op bounded ⟨token, _⟩
    have trivia := skip_bounds text p bounded
    have operator := ScalarExpression.binaryToken_bounds token.terminal
    exact ⟨Nat.lt_of_le_of_lt trivia.1 operator.2.1, operator.2.2⟩

theorem symbol_extent {text p byte after} (bounded : p ≤ List.length text + 1)
    (token : SymbolAt text p byte after) : p < after ∧ after ≤ text.length + 1 := by
  obtain ⟨found, nonzero⟩ := symbolAt_iff.mp token
  exact found ▸ symbol_bounds bounded (found ▸ nonzero)

inductive GroupAt {text : Source} (atom child : Grammar text α) (group : α → α) (p : Nat) : Parsed α → Prop
  | atom {v} : (¬ ∃ after, SymbolAt text p 40 after) → atom.At p v → GroupAt atom child group p v
  | grouped {opened inner closed} : SymbolAt text p 40 opened → child.At opened inner →
      SymbolAt text inner.after 41 closed → GroupAt atom child group p (inner.unary group closed)

def groups {text : Source} (atom child : Grammar text α) (group : α → α) : Grammar text α where
  read := fun p =>
    let opened := symbol text p 40
    if opened = 0 then atom.read p else do
      let inner ← child.read opened
      let closed := symbol text inner.after 41
      if closed = 0 then none else some (inner.unary group closed)
  At := GroupAt atom child group
  recognizes := by
    intro p v bounded
    dsimp only
    constructor
    · intro parsed
      split at parsed
      · exact .atom (ScalarExpression.Precedence.symbol_absent.mp (by assumption)) ((atom.recognizes bounded).mp parsed)
      · rename_i opened
        obtain ⟨inner, inside, last⟩ := Option.bind_eq_some_iff.mp parsed
        split at last
        · contradiction
        · cases last
          exact .grouped (symbolAt_iff.mpr ⟨rfl, opened⟩) ((child.recognizes (symbol_bounds bounded opened).2).mp inside)
            (symbolAt_iff.mpr ⟨rfl, by assumption⟩)
    · intro source
      cases source with
      | atom absent original => simp only [ScalarExpression.Precedence.symbol_absent.mpr absent, ↓reduceIte, (atom.recognizes bounded).mpr original]
      | grouped openAt original closeAt =>
        obtain ⟨opened, first⟩ := symbolAt_iff.mp openAt
        obtain ⟨closed, last⟩ := symbolAt_iff.mp closeAt
        simp only [opened, first, ↓reduceIte, (child.recognizes (symbol_extent bounded openAt).2).mpr original,
          Bind.bind, Option.bind, closed, last]
  bounds := by
    intro p v bounded original
    cases original with
    | atom _ source => exact atom.bounds bounded source
    | grouped openAt source closeAt =>
      have first := symbol_extent bounded openAt
      have inner := child.bounds first.2 source
      have close := symbol_extent inner.2 closeAt
      exact ⟨Nat.lt_trans first.1 (Nat.lt_trans inner.1 close.1), close.2⟩

theorem groups_original {file : OriginalFile} {caller embed} {atom child : Grammar file.prefixBytes α} {group : α → α}
    (base : atom.Original caller embed) (nested : child.Original caller embed)
    (readable : ∀ term, (embed term).Readable caller → (embed (group term)).Readable caller)
    (calls : ∀ term key, key ∈ (embed (group term)).calls → key ∈ (embed term).calls) :
    (groups atom child group).Original caller embed := by
  intro p v started bounded original
  cases original with
  | atom _ source => exact base started bounded source
  | grouped openAt source closeAt =>
    have first := symbol_extent bounded openAt
    have inside := child.bounds first.2 source
    have last := symbol_extent inside.2 closeAt
    exact unary_facts (nested (by omega) first.2 source) (Nat.le_of_lt first.1) (Nat.le_of_lt last.1) (readable _) (calls _)

inductive FactorAt {text : Source} (primary : Grammar text IntegerOperand) (p : Nat) : Parsed IntegerOperand → Prop
  | primary {v} : (¬ ∃ after, WordAt text (skip text p) ("abs".toList.map Char.toNat) after) →
      primary.At p v → FactorAt primary p v
  | absolute {after v} : WordAt text (skip text p) ("abs".toList.map Char.toNat) after → primary.At after v →
      FactorAt primary p (v.unary (.unary .absolute) v.after)

def factors {text : Source} (primary : Grammar text IntegerOperand) : Grammar text IntegerOperand where
  read := fun p =>
    let after := wordAfter text (skip text p) ("abs".toList.map Char.toNat)
    if after = 0 then primary.read p else (primary.read after).map (fun v => v.unary (.unary .absolute) v.after)
  At := FactorAt primary
  recognizes := by
    intro p v bounded
    dsimp only
    constructor
    · intro parsed
      split at parsed
      · exact .primary (ScalarExpression.Precedence.wordAfter_absent.mp (by assumption)) ((primary.recognizes bounded).mp parsed)
      · obtain ⟨inner, source, rfl⟩ := Option.map_eq_some_iff.mp parsed
        have keyword := ScalarExpression.Precedence.wordAfter_sound (by assumption)
        exact .absolute keyword ((primary.recognizes keyword.bounds.2).mp source)
    · intro original
      cases original with
      | primary absent source => simp only [ScalarExpression.Precedence.wordAfter_absent.mpr absent, ↓reduceIte, (primary.recognizes bounded).mpr source]
      | absolute keyword source =>
        have extent := keyword.bounds
        simp only [keyword.complete, show _ ≠ 0 from Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) extent.1),
          ↓reduceIte, (primary.recognizes extent.2).mpr source, Option.map_some]
  bounds := by
    intro p v bounded original
    cases original with
    | primary _ source => exact primary.bounds bounded source
    | absolute keyword source =>
      have trivia := skip_bounds text p bounded
      have mark := keyword.bounds
      have extent := primary.bounds mark.2 source
      exact ⟨Nat.lt_of_le_of_lt trivia.1 (Nat.lt_trans mark.1 extent.1), extent.2⟩

theorem factors_original {file : OriginalFile} {caller} {primary : Grammar file.prefixBytes IntegerOperand}
    (leaves : primary.Original caller .integer) : (factors primary).Original caller ExpressionActual.integer := by
  intro p v started bounded original
  cases original with
  | primary _ source => exact leaves started bounded source
  | absolute keyword source =>
    have trivia := skip_bounds file.prefixBytes p bounded
    have extent := keyword.bounds
    exact unary_facts (leaves (by omega) extent.2 source) (by omega) (Nat.le_refl _) (fun _ => trivial) (fun _ h => h)

def terms {text : Source} (primary : Grammar text IntegerOperand) : Grammar text IntegerOperand :=
  chain (integerOperators text .multiplying) (factors primary) (factors primary) IntegerOperand.binary

theorem integer_chain_original {file : OriginalFile} {caller} {level}
    {first next : Grammar file.prefixBytes IntegerOperand} (head : first.Original caller ExpressionActual.integer)
    (tail : next.Original caller ExpressionActual.integer) :
    (chain (integerOperators file.prefixBytes level) first next IntegerOperand.binary).Original caller ExpressionActual.integer :=
  chain_original head tail (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => List.mem_append.mp)

theorem terms_original {file : OriginalFile} {caller} {primary : Grammar file.prefixBytes IntegerOperand}
    (leaves : primary.Original caller ExpressionActual.integer) : (terms primary).Original caller ExpressionActual.integer :=
  integer_chain_original (factors_original leaves) (factors_original leaves)

end Silver.ScalarFunctions.Occurrence.Mixed
