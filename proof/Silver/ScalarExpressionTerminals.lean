module

public import Silver.ScalarExpressionAtoms

@[expose] public section

/-! Independent source terminals, their complete readers and cursor bounds. -/
namespace Silver.ScalarExpression

theorem skip_bounds (text : Source) (position : Nat) (bound : position ≤ text.length + 1) :
    position ≤ skip text position ∧ skip text position ≤ text.length + 1 := by
  by_cases zero : position = 0
  · simp [skip, zero]
  · simpa only [skip, zero, ↓reduceIte] using
      Cursor.triviaPosition_bounds text position (by omega) bound

theorem symbol_bounds {text : Source} {position byte : Nat}
    (bound : position ≤ text.length + 1) (success : symbol text position byte ≠ 0) :
    position < symbol text position byte ∧ symbol text position byte ≤ text.length + 1 := by
  have skipped := skip_bounds text position bound
  unfold symbol at success ⊢
  dsimp only at success ⊢
  split at success
  · contradiction
  · rename_i good
    simp only [good, ↓reduceIte]
    omega

theorem literal_result {number : ScalarLiteral.Result} {negative : Bool} {value : Parsed}
    (found : literal number negative = some value) :
    number.after ≠ 0 ∧ value = ⟨number.after, .literal (signedValue number.value negative)⟩ := by
  simp only [literal] at found
  split at found
  · cases found
  · exact ⟨by assumption, (Option.some.inj found).symm⟩

theorem close_result {text : Source} {parsed : Option Parsed} {value : Parsed}
    (found : close text parsed = some value) :
    ∃ original, parsed = some original ∧ symbol text original.after 41 ≠ 0 ∧
      value = {original with after := symbol text original.after 41} := by
  cases parsed with
  | none => cases found
  | some original =>
      change (if symbol text original.after 41 = 0 then none
        else some {original with after := symbol text original.after 41}) = some value at found
      split at found
      · cases found
      · exact ⟨original, rfl, by assumption, (Option.some.inj found).symm⟩

theorem binary_result {left right value : Parsed} {operator : Nat}
    (found : binary left right operator = some value) : value.after = right.after := by
  unfold binary at found
  repeat' first | split at found | (cases found <;> rfl)

/-- A successful complete operator token strictly advances the source cursor. -/
theorem binaryAfter_bounds {text : Source} {position : Nat}
    (success : binaryAfter text position ≠ 0) :
    position < binaryAfter text position ∧ binaryAfter text position ≤ text.length + 1 := by
  unfold binaryAfter at success ⊢
  dsimp only at success ⊢
  split
  · simp_all
  · split
    · omega
    · split
      · split <;> simp_all <;> omega
      · split
        · rename_i named
          have nonzero : nameAfter text position ≠ 0 := named.1
          have pos : position ≠ 0 := by omega
          simpa only [nameAfter, pos, ↓reduceIte] using
            Named.identifierEnd_bounds text position (by simpa [nameAfter, pos] using nonzero)
        · simp_all

theorem binaryAfter_byte_bound {text : Source} {position : Nat}
    (success : binaryAfter text position ≠ 0) : Cursor.byteAt text position ≤ 255 := by
  unfold binaryAfter at success
  dsimp only at success
  split at success
  · contradiction
  · split at success
    · omega
    · split at success
      · omega
      · split at success
        · rename_i named
          rcases named.2 with mod | rem
          · simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at mod
            have first := mod.2 ⟨0, by decide⟩
            change lowercase (Cursor.byteAt text (position + 0)) = 109 at first
            simp only [Nat.add_zero, lowercase] at first
            split at first <;> omega
          · simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at rem
            have first := rem.2 ⟨0, by decide⟩
            change lowercase (Cursor.byteAt text (position + 0)) = 114 at first
            simp only [Nat.add_zero, lowercase] at first
            split at first <;> omega
        · contradiction

theorem lowercase_byte_bound {byte : Nat} (bound : byte ≤ 255) : lowercase byte ≤ 255 := by
  unfold lowercase
  split <;> omega

theorem atom_bounds {text : Source} {position maskFirst maskAfter : Nat} {names : Environment}
    {allowSign : Bool} {value : Parsed} (bound : position ≤ text.length + 1)
    (found : atom text position names maskFirst maskAfter allowSign = some value) :
    position < value.after ∧ value.after ≤ text.length + 1 := by
  have first := skip_bounds text position bound
  unfold atom at found
  dsimp only at found
  split at found
  · cases found
  · rename_i valid
    split at found
    · split at found
      · cases found
      · obtain ⟨numberGood, rfl⟩ := literal_result found
        have next := skip_bounds text (skip text position + 1) (by omega)
        have number := ScalarLiteral.integer_bounds (ScalarLiteral.read_sound next.2 numberGood)
        dsimp only
        exact ⟨by omega, number.2.1⟩
    · split at found
      · obtain ⟨numberGood, rfl⟩ := literal_result found
        have number := ScalarLiteral.integer_bounds (ScalarLiteral.read_sound first.2 numberGood)
        dsimp only
        exact ⟨by omega, number.2.1⟩
      · split at found
        · cases found
        · cases found
          have nonzero : (readReference text (skip text position)).after ≠ 0 := by
            intro zero
            rename_i lookupGood
            have invalid := lookup_invalid text names
              (readReference text (skip text position)).first
              (readReference text (skip text position)).after
              (readReference text (skip text position)).qualifierFirst
              (readReference text (skip text position)).qualifierAfter (by omega)
            exact lookupGood (Or.inl invalid)
          have after := QualifiedNames.read_success text (skip text position) first.2 nonzero
          exact ⟨Nat.lt_of_le_of_lt first.1 after.2.2.1, after.2.2.2⟩

def NoIntegerAt (text : Source) (position : Nat) : Prop :=
  ¬ ∃ value finish, ScalarLiteral.IntegerAt text position value finish

theorem noInteger_iff (text : Source) (position : Nat) (bound : position ≤ text.length + 1) :
    NoIntegerAt text position ↔ (ScalarLiteral.read text position).after = 0 := by
  constructor
  · intro absent
    by_cases failed : (ScalarLiteral.read text position).after = 0
    · exact failed
    · exact False.elim (absent ⟨_, _, ScalarLiteral.read_sound bound failed⟩)
  · intro failed ⟨value, finish, parsed⟩
    have equation := ScalarLiteral.read_complete parsed
    have progress := (ScalarLiteral.integer_bounds parsed).1
    rw [equation] at failed
    dsimp only at failed
    omega

def Sign (byte : Nat) : Prop := byte = 43 ∨ byte = 45

def SymbolAt (text : Source) (position byte finish : Nat) : Prop :=
  skip text position ≠ 0 ∧ skip text position ≤ text.length ∧
    Cursor.byteAt text (skip text position) = byte ∧ finish = skip text position + 1

theorem symbolAt_iff {text : Source} {position byte finish : Nat} :
    SymbolAt text position byte finish ↔ symbol text position byte = finish ∧ finish ≠ 0 := by
  unfold SymbolAt symbol
  dsimp only
  constructor
  · rintro ⟨nonzero, within, byteFound, rfl⟩
    simp [nonzero, Nat.not_lt.mpr within, byteFound]
  · intro found
    split at found
    · omega
    · rename_i valid
      exact ⟨by omega, by omega, by omega, found.1.symm⟩

theorem symbol_after_dot {text : Source} {position byte : Nat}
    (dotted : QualifiedNames.singleDot text (skip text position)) (different : byte ≠ 46) :
    symbol text position byte = 0 := by
  simp [symbol, dotted.2.2.1, Ne.symm different]

/-- A delimiter other than dot fixes a preceding identifier as a bare scalar
reference, including array names followed by an opening parenthesis. -/
theorem reference_before_symbol {text : Source} {position after byte finish : Nat} {bytes : Source}
    (nonzero : skip text position ≠ 0)
    (named : Named.IdentifierAt text (skip text position) bytes after)
    (separated : SymbolAt text after byte finish) (notDot : byte ≠ 46) :
    readReference text (skip text position) = ⟨skip text position, after, 0, 0⟩ := by
  have bare : ¬ QualifiedNames.singleDot text (skip text after) := by
    intro dotted
    exact notDot (separated.2.2.1.symm.trans dotted.2.2.1)
  have parsed : QualifiedNames.At text position ⟨skip text position, after, 0, 0⟩ :=
    .bare (show 0 < skip text position from Nat.pos_of_ne_zero nonzero) named bare
  change QualifiedNames.read text (QualifiedNames.skip text position) = _
  rw [QualifiedNames.read_skipped]
  exact QualifiedNames.read_complete parsed

inductive AtomAt (text : Source) (names : Environment) (maskFirst maskAfter : Nat)
    (allowSign : Bool) (position : Nat) : Parsed → Prop
  | unsigned {value finish : Nat} :
      skip text position ≠ 0 → skip text position ≤ text.length →
      ¬ Sign (Cursor.byteAt text (skip text position)) →
      ScalarLiteral.IntegerAt text (skip text position) value finish →
      AtomAt text names maskFirst maskAfter allowSign position
        ⟨finish, .literal (Int.ofNat value)⟩
  | signed {value finish : Nat} :
      skip text position ≠ 0 → skip text position ≤ text.length →
      Sign (Cursor.byteAt text (skip text position)) → allowSign = true →
      ScalarLiteral.IntegerAt text (skip text (skip text position + 1)) value finish →
      AtomAt text names maskFirst maskAfter allowSign position
        ⟨finish, .literal (signedValue value (Cursor.byteAt text (skip text position) == 45))⟩
  | name {reference : NameReference} {index : Nat} :
      skip text position ≠ 0 → skip text position ≤ text.length →
      ¬ Sign (Cursor.byteAt text (skip text position)) →
      NoIntegerAt text (skip text position) →
      QualifiedNames.At text (skip text position) reference →
      lookup text names reference.first reference.after reference.qualifierFirst reference.qualifierAfter = index → index ≠ 0 →
      ¬ QualifiedNames.masked text reference maskFirst maskAfter = true →
      AtomAt text names maskFirst maskAfter allowSign position ⟨reference.after, .name index⟩

theorem atom_sound {text : Source} {names : Environment} {position maskFirst maskAfter : Nat}
    {allowSign : Bool} {value : Parsed} (bound : position ≤ text.length + 1)
    (found : atom text position names maskFirst maskAfter allowSign = some value) :
    AtomAt text names maskFirst maskAfter allowSign position value := by
  have first := skip_bounds text position bound
  unfold atom at found
  dsimp only at found
  split at found
  · cases found
  · rename_i valid
    split at found
    · rename_i sign
      split at found
      · cases found
      · rename_i allowed
        obtain ⟨numberGood, rfl⟩ := literal_result found
        have next := skip_bounds text (skip text position + 1) (by omega)
        exact .signed (by omega) (by omega) sign (by simpa using allowed)
          (ScalarLiteral.read_sound next.2 numberGood)
    · rename_i notSign
      split at found
      · obtain ⟨numberGood, rfl⟩ := literal_result found
        exact .unsigned (by omega) (by omega) notSign (ScalarLiteral.read_sound first.2 numberGood)
      · rename_i notNumber
        split at found
        · cases found
        · rename_i nameGood
          cases found
          have nonzero : (readReference text (skip text position)).after ≠ 0 := by
            intro zero
            have invalid := lookup_invalid text names
              (readReference text (skip text position)).first
              (readReference text (skip text position)).after
              (readReference text (skip text position)).qualifierFirst
              (readReference text (skip text position)).qualifierAfter (by omega)
            exact nameGood (Or.inl invalid)
          apply AtomAt.name (by omega) (by omega) notSign
            ((noInteger_iff text _ first.2).mpr (by simpa using notNumber))
          · exact QualifiedNames.read_sound text (skip text position) nonzero
          · rfl
          · exact fun failed => nameGood (Or.inl failed)
          · exact fun masked => nameGood (Or.inr masked)

theorem atom_complete {text : Source} {names : Environment} {position maskFirst maskAfter : Nat}
    {allowSign : Bool} {value : Parsed} (bound : position ≤ text.length + 1)
    (parsed : AtomAt text names maskFirst maskAfter allowSign position value) :
    atom text position names maskFirst maskAfter allowSign = some value := by
  have first := skip_bounds text position bound
  cases parsed with
  | unsigned nonzero within notSign number =>
      unfold Sign at notSign
      have numberEquation := ScalarLiteral.read_complete number
      have progress := ScalarLiteral.integer_bounds number
      simp [atom, nonzero, Nat.not_lt.mpr within, notSign, numberEquation,
        literal, show _ ≠ 0 from Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) progress.1), signedValue]
  | signed nonzero within sign allowed number =>
      unfold Sign at sign
      have numberEquation := ScalarLiteral.read_complete number
      have progress := ScalarLiteral.integer_bounds number
      simp [atom, nonzero, Nat.not_lt.mpr within, sign, allowed, numberEquation,
        literal, show _ ≠ 0 from Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) progress.1)]
  | name nonzero within notSign noNumber identifier found nonzeroIndex unmasked =>
      unfold Sign at notSign
      have numberEquation := (noInteger_iff text _ first.2).mp noNumber
      have nameEquation := QualifiedNames.read_complete identifier
      simp [atom, nonzero, Nat.not_lt.mpr within, notSign, numberEquation,
        readReference, nameEquation, found, nonzeroIndex, unmasked]

/-- Operator terminals are described independently of the operator reader. -/
inductive BinaryTokenAt (text : Source) (position : Nat) : Nat → Prop
  | symbol : 0 < position → position ≤ text.length →
      (Cursor.byteAt text position = 43 ∨ Cursor.byteAt text position = 45 ∨
        Cursor.byteAt text position = 42) → BinaryTokenAt text position (position + 1)
  | divide : 0 < position → position ≤ text.length → Cursor.byteAt text position = 47 →
      ¬ (position < text.length ∧ Cursor.byteAt text (position + 1) = 61) →
      BinaryTokenAt text position (position + 1)
  | word {bytes : Source} {after : Nat} : 0 < position →
      Named.IdentifierAt text position bytes after →
      (Named.canonicalName text position after = ("mod".toList.map Char.toNat) ∨
        Named.canonicalName text position after = ("rem".toList.map Char.toNat)) →
      BinaryTokenAt text position after

theorem binaryToken_bounds {text : Source} {position after : Nat}
    (token : BinaryTokenAt text position after) :
    0 < position ∧ position < after ∧ after ≤ text.length + 1 := by
  cases token with
  | symbol positive within _ | divide positive within _ _ => omega
  | word positive named _ =>
      have bounds := Named.identifier_bounds named
      exact ⟨positive, bounds.2.2.1, bounds.2.2.2⟩

theorem binaryToken_not_close {text : Source} {position after : Nat}
    (token : BinaryTokenAt text position after) : Cursor.byteAt text position ≠ 41 := by
  cases token with
  | symbol _ _ operators => omega
  | divide _ _ slash _ => omega
  | word _ named _ =>
      cases named with
      | identifier _ letter _ => simp only [Named.letter, decide_eq_true_eq] at letter; omega

theorem binaryAfter_sound {text : Source} {position : Nat}
    (success : binaryAfter text position ≠ 0) :
    BinaryTokenAt text position (binaryAfter text position) := by
  unfold binaryAfter at success ⊢
  dsimp only at success ⊢
  split
  · simp_all
  · rename_i valid
    split
    · exact .symbol (by omega) (by omega) (by assumption)
    · split
      · split
        · simp_all
        · exact .divide (by omega) (by omega) (by assumption) (by assumption)
      · split
        · rename_i matched
          have positive : position ≠ 0 := by omega
          have identified : Named.identifierEnd text position ≠ 0 := by
            simpa [nameAfter, positive] using matched.1
          obtain ⟨bytes, named⟩ := Named.identifierEnd_sound text position identified
          have bounds := Named.identifierEnd_bounds text position identified
          apply BinaryTokenAt.word (bytes := bytes) (by omega)
          · simpa [nameAfter, positive] using named
          · have nameBounds : nameAfter text position = Named.identifierEnd text position := by simp [nameAfter, positive]
            rcases matched.2 with mod | rem
            · exact Or.inl ((Named.nameIs_iff text position _ (("mod".toList.map Char.toNat)) (by omega)
                (by omega) (by omega)).mp mod)
            · exact Or.inr ((Named.nameIs_iff text position _ (("rem".toList.map Char.toNat)) (by omega)
                (by omega) (by omega)).mp rem)
        · simp_all

theorem binaryAfter_complete {text : Source} {position after : Nat}
    (token : BinaryTokenAt text position after) : binaryAfter text position = after := by
  cases token with
  | symbol positive within operators => simp [binaryAfter, show position ≠ 0 by omega, Nat.not_lt.mpr within, operators]
  | divide positive within slash notEqual =>
      simp [binaryAfter, show position ≠ 0 by omega, Nat.not_lt.mpr within, slash, notEqual]
  | word positive named spelling =>
      have eq := Named.identifierEnd_complete named
      have bounds := Named.identifier_bounds named
      have letter : Named.letter (Cursor.byteAt text position) = true := by cases named; assumption
      have charRange := letter
      simp only [Named.letter, decide_eq_true_eq] at charRange
      have names : Named.nameIs text position after (("mod".toList.map Char.toNat)) = true ∨
          Named.nameIs text position after (("rem".toList.map Char.toNat)) = true := by
        rcases spelling with mod | rem
        · exact Or.inl ((Named.nameIs_iff text position after _ (by omega) (by omega) bounds.2.2.2).mpr mod)
        · exact Or.inr ((Named.nameIs_iff text position after _ (by omega) (by omega) bounds.2.2.2).mpr rem)
      change Named.nameIs text position after [109, 111, 100] = true ∨
        Named.nameIs text position after [114, 101, 109] = true at names
      have within : position ≤ text.length := by cases named; assumption
      simp [binaryAfter, nameAfter, show position ≠ 0 by omega, Nat.not_lt.mpr within,
        show Cursor.byteAt text position ≠ 43 by omega, show Cursor.byteAt text position ≠ 45 by omega,
        show Cursor.byteAt text position ≠ 42 by omega, show Cursor.byteAt text position ≠ 47 by omega,
        eq, show after ≠ 0 by omega, names]

def inner (text : Source) (position : Nat) : Nat := skip text (skip text position + 1)

def Opens (text : Source) (position : Nat) : Prop :=
  skip text position ≠ 0 ∧ skip text position ≤ text.length ∧
    Cursor.byteAt text (skip text position) = 40 ∧ inner text position ≤ text.length

theorem opens_bounds {text : Source} {position : Nat}
    (bound : position ≤ text.length + 1) (opened : Opens text position) :
    0 < position ∧ position < inner text position ∧ inner text position ≤ text.length := by
  have first := skip_bounds text position bound
  have second := skip_bounds text (skip text position + 1) (by have h := opened.2.1; omega)
  have positive : position ≠ 0 := by
    intro zero
    have nozero := opened.1
    simp [skip, zero] at nozero
  exact ⟨by omega, by unfold inner; omega, opened.2.2.2⟩

end Silver.ScalarExpression
