import Silver.Entry
import Silver.NameSlots
import Silver.ProcedureNameTerminals

/-! The numeric range in the declaration before the local procedure. -/
namespace Silver.Entry705
open Gaps ScalarExpression Precedence

theorem digitRead {t : Source} {p : Nat} (pos : p ≠ 0) (within : p ≤ t.length)
    (lo : 48 ≤ Cursor.byteAt t p) (hi : Cursor.byteAt t p ≤ 57)
    (next : Cursor.byteAt t (skip t (p+1)) = 46 ∨ Cursor.byteAt t (skip t (p+1)) = 59) :
    ScalarLiteral.read t p = ⟨p+1, Cursor.byteAt t p - 48⟩ := by
  have separator : whitespace (Cursor.byteAt t (p+1)) = true ∨
      Cursor.byteAt t (p+1) = 45 ∨ Cursor.byteAt t (p+1) = 46 ∨ Cursor.byteAt t (p+1) = 59 := by
    by_cases white : whitespace (Cursor.byteAt t (p+1)) = true
    · exact .inl white
    by_cases dash : Cursor.byteAt t (p+1) = 45
    · exact .inr (.inl dash)
    have same : skip t (p+1) = p+1 := by
      rw [skip, ite_eq_right (by omega), Cursor.triviaPosition_equation _ _ (by omega) (by omega)]
      simp [white, dash]
    rw [same] at next
    exact .inr (.inr next)
  simp only [whitespace, Bool.or_eq_true, beq_iff_eq] at separator
  have digit : ScalarLiteral.digitValue (Cursor.byteAt t p) = Cursor.byteAt t p - 48 :=
    ite_eq_left ⟨lo, hi⟩
  have rest : ScalarLiteral.digitValue (Cursor.byteAt t (p+1)) = 16 := by
    unfold ScalarLiteral.digitValue
    split <;> (try omega)
    split <;> (try omega)
    split <;> omega
  have closed : identifierCharacter (Cursor.byteAt t (p+1)) = false := by
    simp [identifierCharacter]
    omega
  have numeral : ScalarLiteral.numeral t p 10 = ⟨p+1, Cursor.byteAt t p - 48⟩ := by
    rw [ScalarLiteral.numeral, ite_eq_right pos]
    apply ScalarLiteral.digitsAt_complete (by decide) (by decide)
    refine .digit within (by rw [digit]; omega) (by rw [digit]; unfold ScalarLiteral.maxMagnitude; omega) ?_
    rw [digit, Nat.zero_mul, Nat.zero_add]
    have small : Cursor.byteAt t p - 48 ≤ ScalarLiteral.maxMagnitude := by
      unfold ScalarLiteral.maxMagnitude
      omega
    by_cases here : p+1 ≤ t.length
    · exact .stopped here small (by rw [rest]; decide) (by omega)
    · exact .ending (by omega) small
  have noBase : ¬ ScalarLiteral.DelimiterAt t (p+1) := by unfold ScalarLiteral.DelimiterAt; omega
  have noExponent : ¬ (p+1 ≤ t.length ∧
      (Cursor.byteAt t (p+1) = 69 ∨ Cursor.byteAt t (p+1) = 101)) := by omega
  simp [ScalarLiteral.read, ScalarLiteral.mantissa, numeral, noBase,
    ScalarLiteral.powerAt, noExponent, closed]

theorem digitParse {t : Source} {p q : Nat} (pos : p ≠ 0) (within : p ≤ t.length)
    (first : skip t q = p)
    (lo : 48 ≤ Cursor.byteAt t p) (hi : Cursor.byteAt t p ≤ 57)
    (next : Cursor.byteAt t (skip t (p+1)) = 46 ∨ Cursor.byteAt t (skip t (p+1)) = 59)
    (names : Environment) (arrays : ArrayBindings.Table) :
    ArrayGrammar.parseFuel (t.length+1) t q names arrays 0 0 true .allElements =
      some ⟨p+1, .literal (((Cursor.byteAt t p - 48 : Nat) : Int))⟩ := by
  have stable : skip t p = p := by
    rw [← first]
    exact Predicate.skipAt_idempotent t q
  have plain : ¬ (Cursor.byteAt t p = 43 ∨ Cursor.byteAt t p = 45) := by omega
  have notLetter : Named.letter (Cursor.byteAt t p) = false := by simp [Named.letter]; omega
  have noName : nameAfter t p = 0 := by simp [nameAfter, Named.identifierEnd, notLetter]
  have noAbs : wordAfter t p ("abs".toList.map Char.toNat) = 0 := by
    simp [wordAfter, noName]
  have noOpen : symbol t p 40 = 0 := by simp [symbol, stable, show Cursor.byteAt t p ≠ 40 by omega]
  have stopped : binaryAfter t (skip t (p+1)) = 0 := by
    have punct : Named.letter (Cursor.byteAt t (skip t (p+1))) = false := by
      simp [Named.letter]; omega
    have noId : nameAfter t (skip t (p+1)) = 0 := by
      simp [nameAfter, Named.identifierEnd, punct]
    simp [binaryAfter, noId, show Cursor.byteAt t (skip t (p+1)) ≠ 47 by omega]
    omega
  have stop (level) : operatorAfter t (skip t (p+1)) level = 0 := by
    simp [operatorAfter, stopped]
  have read := digitRead pos within lo hi next
  have leaf : atom t p names 0 0 false =
      some ⟨p+1, .literal (((Cursor.byteAt t p - 48 : Nat) : Int))⟩ := by
    simp [atom, stable, pos, within, plain, read, literal, signedValue]
  have unsigned : ¬ AtLevel t p .adding := plain
  have bound : ¬ (p = 0 ∨ p > t.length) := by omega
  rw [ArrayGrammar.parseFuel, readNested, readExpression, readSignedTerm]
  simp only [first, bound, unsigned, not_false_eq_true, ↓reduceIte, readTerm,
    readFactor, noAbs, readPrimary, noOpen, ArrayGrammar.tableAtom, stable, leaf,
    Option.isSome_some, Option.bind_some]
  have tail (level : Level) (reader : Nat → Option ScalarExpression.Parsed) (e : Integer.Expr) :
      readTail t level reader ⟨p+1, e⟩ = some ⟨p+1, e⟩ := by
    rw [readTail, ite_eq_left (stop level)]
  rw [tail, Option.bind_some, tail]

theorem digitSummary {t : Source} {p q : Nat} (pos : p ≠ 0) (within : p ≤ t.length)
    (first : skip t q = p)
    (lo : 48 ≤ Cursor.byteAt t p) (hi : Cursor.byteAt t p ≤ 57)
    (next : Cursor.byteAt t (skip t (p+1)) = 46 ∨ Cursor.byteAt t (skip t (p+1)) = 59)
    (names : Environment) (arrays : ArrayBindings.Table) :
    ArrayGrammar.read t q names arrays =
      ⟨p+1, .singleton (((Cursor.byteAt t p - 48 : Nat) : Int)), 1, true⟩ := by
  have withinInt : Integer.InRange (((Cursor.byteAt t p - 48 : Nat) : Int)) := by
    unfold Integer.InRange Integer.minValue Integer.maxValue
    omega
  have bounded : (Integer.Interval.singleton (((Cursor.byteAt t p - 48 : Nat) : Int))).Bounded :=
    ⟨withinInt, withinInt⟩
  have nonempty : (Integer.Interval.singleton ((Cursor.byteAt t p - 48 : Nat) : Int)).isEmpty = false := by
    simp [Integer.Interval.singleton, Integer.Interval.isEmpty]
  rw [ArrayGrammar.read, digitParse pos within first lo hi next]
  simp [ArrayGrammar.summarize, leaves, maxOperands, Integer.Expr.infer, Integer.accepted,
    Integer.checked, bounded, nonempty, isStatic]

theorem firstSymbol {t : Source} {q : Nat} {word : String} {flag : Bool} {code : Nat}
    (bounded : q ≤ t.length + 1)
    (hit : Compose.fixedAfter t q word flag ≠ 0)
    (positive : 0 < word.toList.length)
    (head : (word.toList[0]).toNat = code)
    (symbol : Named.letter code = false) :
    Cursor.byteAt t (skip t q) = code := by
  have matched := (Predicate.fixedAfter_fields bounded hit).2.2.1
  simp only [Compose.fixedAt, Bool.and_eq_true, decide_eq_true_eq] at matched
  have x := matched.1.2 ⟨0, by simpa only [List.length_map]⟩
  simp only [Nat.add_zero, List.getElem_map] at x
  exact Predicate.lowercase_symbol symbol (x.trans head)

theorem singleDigit {t : Source} {q r : Nat} {word : String} {code : Nat}
    (bounded : q ≤ t.length + 1)
    (hit : Compose.fixedAfter t q word true = r) (finish : r ≠ 0)
    (length : word.toList.length = 1)
    (head : (word.toList[0]'(by omega)).toNat = code)
    (lo : 48 ≤ code) (hi : code ≤ 57)
    (next : Cursor.byteAt t (skip t r) = 46 ∨ Cursor.byteAt t (skip t r) = 59)
    (names : Environment) (arrays : ArrayBindings.Table) :
    ArrayGrammar.read t q names arrays =
      ⟨r, .singleton (((code - 48 : Nat) : Int)), 1, true⟩ := by
  have ok : Compose.fixedAfter t q word true ≠ 0 := hit ▸ finish
  have letter : Named.letter code = false := by simp [Named.letter]; omega
  have start := firstSymbol bounded ok (by omega) head letter
  obtain ⟨pos, size, _, endAt⟩ := Predicate.fixedAfter_fields bounded ok
  rw [length] at size endAt
  have endEq : r = skip t q + 1 := hit.symm.trans endAt
  rw [endEq] at next ⊢
  rw [← start] at lo hi ⊢
  exact digitSummary pos (Nat.le_of_succ_le_succ size) rfl lo hi next names arrays

open Compose in
theorem smallRange {k tail rows} (h : Layout k tail rows)
    (names : Environment) (arrays : ArrayBindings.Table) :
    scalarConstraintAt (natBytes (bytes tail rows)) (cursor rows 16) names .full arrays =
      ⟨cursor rows 20, ⟨0, 9⟩⟩ := by
  have pos (i : Nat) : cursor rows i ≠ 0 := Nat.succ_ne_zero _
  have rng := fixed h (i := 16) (s := "range") (word := true) rfl (by decide)
  have low := fixed h (i := 17) (s := "0") (word := true) rfl (by decide)
  have dot := fixed h (i := 18) (s := "..") (word := false) rfl (by decide)
  have high := fixed h (i := 19) (s := "9") (word := true) rfl (by decide)
  have semi := fixed h (i := 20) (s := ";") (word := false) rfl (by decide)
  let t := (bytes tail rows).map UInt8.toNat
  have bound (i : Nat) (s : String) (flag : Bool) (w : 0 < s.toList.length)
      (eq : fixedAfter t (cursor rows i) s flag = cursor rows (i+1)) :
      cursor rows (i+1) ≤ t.length + 1 :=
    eq ▸ fixedAfter_result_bound t _ s flag w
  have dots := firstSymbol (code := 46) (word := "..") (flag := false)
    (bound 17 "0" true (by decide) low) (by rw [dot]; exact pos _) (by decide) rfl (by decide)
  have stop := firstSymbol (code := 59) (word := ";") (flag := false)
    (bound 19 "9" true (by decide) high) (by rw [semi]; exact pos _) (by decide) rfl (by decide)
  have l := singleDigit (code := 48) (bound 16 "range" true (by decide) rng) low
    (pos _) rfl rfl (by decide) (by decide) (.inl dots) names arrays
  have u := singleDigit (code := 57) (bound 18 ".." false (by decide) dot) high
    (pos _) rfl rfl (by decide) (by decide) (.inr stop) names arrays
  unfold natBytes
  rw [scalarConstraintAt, rng, ite_eq_right (pos _)]
  simp only [t] at l u
  simp only [l, dot, u, pos, false_or]
  rfl

open Compose in
/-- Recover Small's exact range and end from the shifted physical input. -/
theorem parts {k tail rows} (h : Layout k tail rows) (s : ParserState)
    (start : s.position = cursor rows 12) :
    let t := natBytes (bytes tail rows)
    let x := subtypeDeclarationParts t s
    x.constraint.bounds = ⟨0, 9⟩ ∧ x.following = cursor rows 21 := by
  have keyword := fixed h (i := 12) (s := "subtype") (word := true) rfl (by decide)
  have token : (Defining.tokens k)[13]? = some (Defining.ascii "small") := rfl
  obtain ⟨p, hp, _⟩ := Defining.occurrence (parsed h) ⟨[], rfl⟩ token
  obtain ⟨first, after, _⟩ := Gaps.name h token (by decide) (by decide) hp
  have isWord := fixed h (i := 14) (s := "is") (word := true) rfl (by decide)
  have intWord := fixed h (i := 15) (s := "integer") (word := true) rfl (by decide)
  have semi := fixed h (i := 20) (s := ";") (word := false) rfl (by decide)
  let t := natBytes (bytes tail rows)
  have bound : cursor rows 15 ≤ t.length + 1 :=
    isWord ▸ fixedAfter_result_bound t (cursor rows 14) "is" true (by decide)
  have skipped : fixedAfter t (skipAt t (cursor rows 15)) "integer" true = cursor rows 16 :=
    (Predicate.fixedAfter_skipped bound "integer" true).trans intWord
  change fixedAfter t (cursor rows 12) "subtype" true = cursor rows 13 at keyword
  change fixedAfter t (cursor rows 14) "is" true = cursor rows 15 at isWord
  change fixedAfter t (cursor rows 20) ";" false = cursor rows 21 at semi
  have rangeEq := smallRange h s.scalarNames s.arrayNames.table
  dsimp only [subtypeDeclarationParts]
  simp only [t] at keyword isWord semi skipped
  simp only [start, keyword, first, after, isWord, skipped, rangeEq, semi, and_self]

open Compose in
theorem subtypeStep {k tail rows} (h : Layout k tail rows) (s : ParserState)
    (start : s.position = cursor rows 12)
    (ok : (subtypeDeclarationAt (natBytes (bytes tail rows)) s false).position ≠ 0) :
    let t := natBytes (bytes tail rows)
    (subtypeDeclarationAt t s false).position = cursor rows 21 ∧
    (subtypeDeclarationAt t s false).procedures = s.procedures := by
  dsimp only
  unfold subtypeDeclarationAt at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · exact False.elim (ok rfl)
  · rename_i allowed
    rw [ite_eq_right allowed]
    exact ⟨(parts h s start).2, rfl⟩

end Silver.Entry705
