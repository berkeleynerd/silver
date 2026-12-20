import Silver.Lexemes713

namespace Silver.Dispatch713
open Gaps ReportMatch ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed
open ScalarExpression (skip symbol)
open ScalarExpression.Precedence (Level)
open Predicate (ParseContext)

structure Digit (t : Source) (p q n : Nat) : Prop where
  start : Starts t p n
  low : 48 ≤ n
  high : n ≤ 57
  number : ScalarLiteral.read t (skip t p) = ⟨q, n-48⟩
  positive : q ≠ 0

theorem digitToken {t : Source} {p q n e : Nat} {w : String}
    (bounded : p ≤ t.length + 1) (token : Compose.fixedAfter t p w true = q) (positive : q ≠ 0)
    (one : w.toList.length = 1) (head : (w.toList[0]'(by omega)).toNat = n)
    (low : 48 ≤ n) (high : n ≤ 57)
    (next : lowercase (Cursor.byteAt t (skip t q)) = e) (kind : EndCode e) : Digit t p q n := by
  have ok : Compose.fixedAfter t p w true ≠ 0 := token ▸ positive
  obtain ⟨start, fit, matched, last⟩ := Predicate.fixedAfter_fields bounded ok
  rw [one] at fit last
  have finish : q = skip t p + 1 := token.symm.trans last
  have letter : Named.letter n = false := by simp [Named.letter]; omega
  have first : Cursor.byteAt t (skip t p) = n :=
    Entry705.firstSymbol bounded ok (by omega) head letter
  have inText : skip t p ≤ t.length := Nat.le_of_succ_le_succ fit
  have code : lowercase (Cursor.byteAt t (skip t p)) = n :=
    (Installation.leading ok (by omega)).trans head
  have boundary : ¬ (q ≤ t.length ∧ identifierCharacter (Cursor.byteAt t q) = true) := by
    simp only [Compose.fixedAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_true,
      Bool.false_eq_true, false_or, Bool.not_eq_true', decide_eq_true_eq, List.length_map, one] at matched
    rw [finish]
    rcases matched.2 with beyond | closed
    · exact fun h => Nat.not_le_of_gt beyond h.1
    · exact fun h => Bool.noConfusion (closed.symm.trans h.2)
  have delimiter : ¬ ScalarLiteral.DelimiterAt t q := by
    rintro ⟨_, symbol, _⟩
    have stable : skip t q = q := by
      rw [skip, ite_eq_right positive, Cursor.triviaPosition_equation _ _ (by omega) (by omega)]
      rcases symbol with a | a <;> simp [a, whitespace]
    rw [stable] at next
    unfold EndCode at kind
    rcases symbol with a | a
    · rw [a] at next; change 35 = e at next; omega
    · rw [a] at next; change 58 = e at next; omega
  have stop : ∀ _ : q ≤ t.length, ¬ ScalarLiteral.digitValue (Cursor.byteAt t q) < 10 ∧
      Cursor.byteAt t q ≠ 95 ∧ Cursor.byteAt t q ≠ 69 ∧ Cursor.byteAt t q ≠ 101 := by
    intro present
    have absent : identifierCharacter (Cursor.byteAt t q) = false :=
      Bool.eq_false_iff.mpr fun h => boundary ⟨present, h⟩
    simp [identifierCharacter] at absent
    unfold ScalarLiteral.digitValue
    split
    · omega
    split
    · omega
    split <;> omega
  have number : ScalarLiteral.NumeralAt t 10 (skip t p) (n-48) q := by
    have value : ScalarLiteral.digitValue (Cursor.byteAt t (skip t p)) = n-48 := by
      rw [first]; exact ite_eq_left ⟨low, high⟩
    have small : n-48 ≤ ScalarLiteral.maxMagnitude := by unfold ScalarLiteral.maxMagnitude; omega
    refine ⟨Nat.pos_of_ne_zero start, by decide, by decide, .digit inText
      (by rw [value]; omega) (by rw [value, Nat.zero_mul, Nat.zero_add]; exact small) ?_⟩
    rw [value, Nat.zero_mul, Nat.zero_add, ← finish]
    by_cases here : q ≤ t.length
    · exact .stopped here small (stop here).1 (stop here).2.1
    · exact .ending (by omega) small
  refine ⟨⟨code, start, inText⟩, low, high, ScalarLiteral.read_complete
    (.literal (number := ⟨q, n-48, 10⟩) (.decimal number delimiter) (.unchanged ?_) boundary), positive⟩
  rintro ⟨here, a | a⟩
  · exact (stop here).2.2.1 a
  · exact (stop here).2.2.2 a

/-- The production integer grammar immediately below precedence parsing. -/
def primary (file : OriginalFile) (ctx : ParseContext) (cat : Visibility.Catalog)
    (mask : PackageBindings.NameSpan) (r : Readers file.prefixBytes) (mode : ScalarExpression.ArrayReadMode) :=
  let extra : PackageBindings.NameSpan := ⟨ctx.maskFirst, ctx.maskAfter⟩
  let plain := unmasked extra (objects file.prefixBytes ctx.scalarNames ctx.arrayTable mask)
  let indexed := elements ctx.scalarNames ctx.arrayTable mask extra mode plain (r.integer .noElements)
  let atom := primaries file ctx cat mask (integerCallGuard file ctx cat mask ctx.scalarNames)
    (r.input mode) .integer indexed
  groups atom (r.integer mode) (IntegerOperand.unary .grouped)

def decimal (q n : Nat) := scalarAtom ⟨q, .literal (Int.ofNat (n-48))⟩

theorem Digit.skipped {t p q n} (d : Digit t p q n) : Digit t (skip t p) q n := by
  refine ⟨d.start.stable, d.low, d.high, ?_, d.positive⟩
  rw [show skip t (skip t p) = skip t p from QualifiedNames.skip_idempotent ..]
  exact d.number

theorem Digit.leaf {file : OriginalFile} {ctx : ParseContext} {p q n}
    (d : Digit file.prefixBytes p q n) (bound : p ≤ file.prefixBytes.length + 1)
    (visible : ctx.maskFirst = 0 ∨ ctx.maskFirst < ctx.maskAfter) (cat mask r mode) :
    (primary file ctx cat mask r mode).At p (decimal q n) := by
  let t := file.prefixBytes
  have lo := d.low
  have hi := d.high
  have raw := d.start.raw (by simp [Named.letter]; omega)
  have absent : ScalarExpression.nameAfter t (skip t p) = 0 := by
    have notLetter : Named.letter (Cursor.byteAt t (skip t p)) = false := by
      rw [raw]; simp [Named.letter]; omega
    simp [ScalarExpression.nameAfter, Named.identifierEnd, notLetter]
  have missing : QualifiedNames.read t p = {} := by
    have no : QualifiedNames.nameAfter t (QualifiedNames.skip t p) = 0 := absent
    simp [QualifiedNames.read, no]
  have notCall : integerCallGuard file ctx cat mask ctx.scalarNames p = false := by
    simp only [integerCallGuard, d.number, d.positive, false_and, and_false, decide_false]
  have unmasked : extraMask t ⟨ctx.maskFirst, ctx.maskAfter⟩ p = false := by
    rw [extraMask, missing]
    rcases visible with no | smaller
    · simp [QualifiedNames.masked, no]
    · simp [QualifiedNames.masked, Named.equalName, Nat.sub_ne_zero_of_lt smaller]
  have literal : ScalarExpression.atom t p ctx.scalarNames mask.first mask.after false =
      some ⟨q, .literal (Int.ofNat (n-48))⟩ := by
    have number : ScalarLiteral.read t (skip t p) = ⟨q, n-48⟩ := d.number
    have unsigned := d.start.unsigned (by omega) (by omega)
    change ¬ (Cursor.byteAt t (skip t p) = 43 ∨ Cursor.byteAt t (skip t p) = 45) at unsigned
    have good : ¬ (skip t p = 0 ∨ skip t p > t.length) := not_or.mpr ⟨d.start.2.1, Nat.not_lt_of_ge d.start.2.2⟩
    simp [ScalarExpression.atom, good, unsigned, number, d.positive,
      ScalarExpression.literal, ScalarExpression.signedValue]
  exact GroupAt.atom (d.start.noOpen (by omega))
    (PrimaryAt.leaf notCall (ElementAt.leaf ⟨unmasked, ObjectAt.ordinary (ScalarExpression.atom_sound bound literal)⟩))

def Ends (t : Source) (p : Nat) : Prop :=
  ∀ level, ¬ ∃ after op, (integerOperators t level).At p after op

theorem Digit.factor {file : OriginalFile} {ctx : ParseContext} {p q n}
    (d : Digit file.prefixBytes p q n) (bound : p ≤ file.prefixBytes.length + 1)
    (visible : ctx.maskFirst = 0 ∨ ctx.maskFirst < ctx.maskAfter) (cat mask r mode)
    (stop : Ends file.prefixBytes q) :
    (terms (primary file ctx cat mask r mode)).At p (decimal q n) :=
  ⟨_, FactorAt.primary (d.start.plain (by have h := d.high; omega))
    (d.leaf bound visible cat mask r mode), TailAt.stop (stop _)⟩

theorem Digit.integer {file : OriginalFile} {ctx : ParseContext} {p q n}
    (d : Digit file.prefixBytes p q n) (visible : ctx.maskFirst = 0 ∨ ctx.maskFirst < ctx.maskAfter)
    (cat mask r mode) (stop : Ends file.prefixBytes q) :
    (countedInteger (integerLevel file ctx cat mask ctx.scalarNames r mode)).At p (decimal q n) := by
  have lo := d.low
  refine ⟨⟨_, SignedAt.ordinary d.start.2.1 d.start.2.2 (d.start.unsigned (by omega) (by omega))
    (d.skipped.factor (Nat.le_succ_of_le d.start.2.2) visible cat mask r mode stop), .stop (stop _)⟩, ?_⟩
  exact (by decide : 1 + 0 ≤ ScalarExpression.maxOperands)

end Silver.Dispatch713
