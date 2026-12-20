import Silver.HeaderCursor

namespace Silver.Dispatch713
open Gaps ReportMatch Defining ScalarFunctions ScalarFunctions.Occurrence.Mixed
open ScalarExpression ScalarExpression.Precedence

/-- Carry the same bytes when entering a reader indexed by OriginalFile. -/
structure Script (k : Template) (rows : Rows) (t : Source) : Prop where
  original : ∃ tail, Layout k tail rows ∧ t = natBytes (bytes tail rows)

theorem Script.bound {k rows t} (s : Script k rows t) (i : Nat) :
    cursor rows i ≤ t.length+1 := by
  obtain ⟨tail, h, rfl⟩ := s.original
  clear h s
  induction rows generalizing i with
  | nil => simp [cursor]
  | cons a xs ih =>
    cases i with
    | zero => simp [cursor]
    | succ i =>
      have step := ih i
      simp only [cursor, List.take_succ_cons, List.map_cons, List.sum_cons,
        bytes, natBytes, List.length_map, List.length_append] at step ⊢
      omega

theorem Script.token {k rows t} (s : Script k rows t) {i : Nat} {w : String} {word : Bool}
    (slot : (tokens k)[i]? = some (ascii w)) (kind : word = (ascii w).head?.any part) :
    Compose.fixedAfter t (cursor rows i) w word = cursor rows (i+1) := by
  obtain ⟨_, h, rfl⟩ := s.original
  exact fixed h slot kind

theorem Script.hit {k rows t} (s : Script k rows t) {i : Nat} {w : String} {word : Bool}
    (slot : (tokens k)[i]? = some (ascii w)) (kind : word = (ascii w).head?.any part) :
    Compose.fixedAfter t (cursor rows i) w word ≠ 0 := by
  rw [s.token slot kind]
  exact Nat.succ_ne_zero _

theorem Script.head {k rows t} (s : Script k rows t) {i : Nat} {w : String} {word : Bool}
    (slot : (tokens k)[i]? = some (ascii w)) (kind : word = (ascii w).head?.any part)
    (pos : 0 < w.toList.length) :
    lowercase (Cursor.byteAt t (skip t (cursor rows i))) = w.toList[0].toNat :=
  Installation.leading (s.hit slot kind) pos

theorem Script.identifier {k rows t} (s : Script k rows t) {i : Nat} {w : String}
    (slot : (tokens k)[i]? = some (ascii w)) (kind : (ascii w).head?.any part = true)
    (letters : Gaps.letters (ascii w) = true) :
    Compose.nameAfter t (Compose.skipAt t (cursor rows i)) = cursor rows (i+1) := by
  obtain ⟨_, h, rfl⟩ := s.original
  obtain ⟨p, hp, _⟩ := occurrence (parsed h) ⟨[], rfl⟩ slot
  obtain ⟨first, last, _⟩ := Gaps.name h slot kind letters hp
  rw [first, last]

theorem keyword {t p n} {w : String} {flag} (code : lowercase (Cursor.byteAt t (skip t p)) = n)
    (nonempty : 0 < w.toList.length) (other : n ≠ w.toList[0].toNat) : Compose.fixedAfter t p w flag = 0 := by
  apply Decidable.byContradiction
  exact fun present => other (code.symm.trans (Installation.leading present nonempty))

theorem rejectsName {t : Source} {p n} (code : lowercase (Cursor.byteAt t p) = n)
    {w : String} (nonempty : 0 < w.toList.length) (other : n ≠ w.toList[0].toNat) (after : Nat) :
    Named.nameIs t p after (w.toList.map Char.toNat) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at hit
  have atFirst := hit.2 ⟨0, by simpa only [List.length_map]⟩
  exact other (code.symm.trans (by simpa only [Nat.add_zero, List.getElem_map] using atFirst))

def Starts (t : Source) (p n : Nat) : Prop :=
  lowercase (Cursor.byteAt t (skip t p)) = n ∧ skip t p ≠ 0 ∧ skip t p ≤ t.length

theorem Script.starts {k rows t} (s : Script k rows t) {i : Nat} {w : String} {word : Bool}
    (slot : (tokens k)[i]? = some (ascii w)) (kind : word = (ascii w).head?.any part)
    (pos : 0 < w.toList.length) : Starts t (cursor rows i) w.toList[0].toNat := by
  have fields := Predicate.fixedAfter_fields (s.bound i) (s.hit slot kind)
  have within : skip t (cursor rows i) + w.toList.length ≤ t.length + 1 := fields.2.1
  exact ⟨s.head slot kind pos, fields.1, by omega⟩

theorem Starts.raw {t p n} (s : Starts t p n) (punct : Named.letter n = false) :
    Cursor.byteAt t (skip t p) = n := Predicate.lowercase_symbol punct s.1

theorem Starts.stable {t p n} (s : Starts t p n) : Starts t (skip t p) n := by
  unfold Starts
  rw [show skip t (skip t p) = skip t p from QualifiedNames.skip_idempotent ..]
  exact s

theorem Starts.unsigned {t p n} (s : Starts t p n) (plus : n ≠ 43) (minus : n ≠ 45) :
    ¬ AtLevel t (skip t p) .adding := by
  rintro (a | b)
  · exact plus (s.1.symm.trans (by rw [a]; rfl))
  · exact minus (s.1.symm.trans (by rw [b]; rfl))

theorem Starts.plain {t p n} (s : Starts t p n) (other : n ≠ 97) :
    ¬ ∃ after, WordAt t (skip t p) ("abs".toList.map Char.toNat) after := by
  apply wordAfter_absent.mp
  simp only [wordAfter, rejectsName s.1 (w := "abs") (by decide) other, Bool.false_eq_true,
    and_false, ite_false]

theorem Starts.noOpen {t p n} (s : Starts t p n) (other : n ≠ 40) :
    ¬ ∃ after, SymbolAt t p 40 after := by
  apply symbol_absent.mp
  have ne : Cursor.byteAt t (skip t p) ≠ 40 := fun a => other (s.1.symm.trans (by rw [a]; rfl))
  simp [symbol, ne]

theorem Script.symbolAt {k rows t} (s : Script k rows t) {i : Nat} {w : String} {code : Nat}
    (slot : (tokens k)[i]? = some (ascii w)) (kind : false = (ascii w).head?.any part)
    (one : w.toList.length = 1) (head : (w.toList[0]'(by omega)).toNat = code)
    (punct : Named.letter code = false) :
    SymbolAt t (cursor rows i) code (cursor rows (i+1)) := by
  have start : Starts t (cursor rows i) code := head ▸ s.starts slot kind (by omega)
  have last : Compose.fixedAfter t (cursor rows i) w false = skip t (cursor rows i) + w.toList.length :=
    (Predicate.fixedAfter_fields (s.bound i) (s.hit slot kind)).2.2.2
  rw [s.token slot kind, one] at last
  apply symbolAt_iff.mpr
  exact ⟨by simp [symbol, start.2.1, start.raw punct, Nat.not_lt_of_ge start.2.2, last], Nat.succ_ne_zero _⟩

def EndCode (n : Nat) : Prop := n = 60 ∨ n = 116 ∨ n = 41 ∨ n = 59

theorem stopped {t p n} (code : lowercase (Cursor.byteAt t (skip t p)) = n)
    (kind : EndCode n) (level : Level) :
    ¬ ∃ after op, (integerOperators t level).At p after op := by
  rintro ⟨after, op, token, _⟩
  have good := token.complete
  have positive := (ScalarExpression.binaryToken_bounds token.terminal).2
  unfold EndCode at kind
  have noMod := rejectsName code (w := "mod") (by decide) (by change n ≠ 109; omega)
  have noRem := rejectsName code (w := "rem") (by decide) (by change n ≠ 114; omega)
  have noSymbol : ¬ (Cursor.byteAt t (skip t p) = 43 ∨ Cursor.byteAt t (skip t p) = 45 ∨
      Cursor.byteAt t (skip t p) = 42) := by
    unfold lowercase at code
    split at code <;> omega
  have noSlash : Cursor.byteAt t (skip t p) ≠ 47 := by
    intro h
    rw [h] at code
    change 47 = n at code
    omega
  simp only [operatorAfter, binaryAfter, noSymbol, noSlash, noMod, noRem,
    Bool.false_eq_true, or_self, and_false, ite_false, ite_self] at good
  have bounds := ScalarExpression.binaryToken_bounds token.terminal
  omega

end Silver.Dispatch713
