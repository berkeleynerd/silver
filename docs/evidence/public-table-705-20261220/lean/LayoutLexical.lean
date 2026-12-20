import Silver.Gaps
import Silver.ComposeAtomAdmission

namespace Silver.Gaps
open ReportMatch Defining

def cursor (rows : Rows) (i : Nat) :=
  ((rows.take i).map (fun a => a.gap.length + a.raw.length)).sum + 1

def natBytes (xs : Bytes) := xs.map UInt8.toNat

theorem white (b : UInt8) : whitespace b.toNat = space b := by
  have h32 : (b.toNat = 32) ↔ b = 32 := @UInt8.toNat_inj b 32
  have h9 : (b.toNat = 9) ↔ b = 9 := @UInt8.toNat_inj b 9
  have h10 : (b.toNat = 10) ↔ b = 10 := @UInt8.toNat_inj b 10
  have h13 : (b.toNat = 13) ↔ b = 13 := @UInt8.toNat_inj b 13
  apply Bool.eq_iff_iff.mpr
  simp [whitespace, space, eol, h32, h9, h10, h13, or_assoc, or_comm, or_left_comm]

theorem line (b : UInt8) : lineEnd b.toNat = eol b := by
  have h10 : (b.toNat = 10) ↔ b = 10 := @UInt8.toNat_inj b 10
  have h13 : (b.toNat = 13) ↔ b = 13 := @UInt8.toNat_inj b 13
  apply Bool.eq_iff_iff.mpr
  simp [lineEnd, eol, h10, h13, or_comm]

theorem hyphens (b : UInt8) (xs : Bytes) :
    startsComment (natBytes (b :: xs)) = pair b xs := by
  have val (x : UInt8) : (x.toNat = 45) ↔ x = 45 := @UInt8.toNat_inj x 45
  apply Bool.eq_iff_iff.mpr
  cases xs <;> simp [startsComment, natBytes, pair, val]

theorem trivia {mode xs ys} (h : Gap mode xs ys) :
    triviaEnd (if mode then commentEnd (natBytes xs) else natBytes xs) = natBytes ys := by
  induction h with
  | eof mode => cases mode <;> simp [natBytes, triviaEnd, commentEnd]
  | @stop b xs hw hp =>
    have no := (hyphens b xs).trans hp
    change triviaEnd (b.toNat :: natBytes xs) = _
    rw [triviaEnd, white, hw, ite_eq_right (by decide : ¬ false = true), ite_eq_right (by
      exact Bool.eq_false_iff.mp no)]
    rfl
  | @white b xs ys hw _ ih =>
    change triviaEnd (b.toNat :: natBytes xs) = _
    rw [triviaEnd, white, hw, ite_eq_left rfl]
    exact ih
  | @start b xs ys _ hp _ ih =>
    cases xs with
    | nil => simp [pair] at hp
    | cons c xs =>
      simp [pair] at hp
      obtain ⟨rfl, rfl⟩ := hp
      change triviaEnd (45 :: 45 :: natBytes xs) = _
      change triviaEnd (commentEnd (45 :: natBytes xs)) = _ at ih
      rw [commentEnd, ite_eq_right (by decide : ¬ lineEnd 45 = true)] at ih
      rw [triviaEnd, ite_eq_right (by decide : ¬ whitespace 45 = true), ite_eq_left (by rfl)]
      exact ih
  | @inside b xs ys _ ih =>
    change triviaEnd (commentEnd (b.toNat :: natBytes xs)) = _
    rw [commentEnd, line]
    cases br : eol b with
    | false => simp only [br, Bool.not_false, ↓reduceIte] at ih; exact ih
    | true =>
      have h : whitespace b.toNat = true := by rw [white]; simp [space, br]
      simp only [br, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih
      rw [ite_eq_left rfl, triviaEnd, ite_eq_left h]
      exact ih

theorem at_token {tail rows i w} (g : compatible tail rows)
    (token : (rows.map spelling)[i]? = some w) :
    ∃ pre a rest, bytes tail rows = pre ++ (a.gap ++ (a.raw ++ rest)) ∧
      cursor rows i = pre.length + 1 ∧
      cursor rows (i+1) = pre.length + a.gap.length + a.raw.length + 1 ∧
      Gap false (a.gap ++ (a.raw ++ rest)) (a.raw ++ rest) ∧ spelling a = w ∧
      0 < a.raw.length ∧ Defining.boundary w rest = true := by
  induction rows generalizing i with
  | nil => simp at token
  | cons a xs ih =>
    obtain ⟨skip, pos, fin, good⟩ := (show _ ∧ _ ∧ _ ∧ _ from g)
    cases i with
    | zero =>
      have eq : spelling a = w := Option.some.inj token
      subst w
      exact ⟨[], a, bytes tail xs, rfl, rfl, by simp [cursor], skip, rfl, pos, fin⟩
    | succ i =>
      obtain ⟨pre, x, rest, whole, f, e, data⟩ := ih good (i := i) token
      refine ⟨(a.gap ++ a.raw) ++ pre, x, rest, ?_, ?_, ?_, data⟩
      · simp [bytes, whole]
      · simp only [cursor, List.take_succ_cons, List.map_cons, List.sum_cons, List.length_append] at f ⊢
        omega
      · simp only [cursor, List.take_succ_cons, List.map_cons, List.sum_cons, List.length_append] at e ⊢
        omega

theorem skip_at (pre gap rest : Bytes) (h : Gap false (gap ++ rest) rest) :
    Cursor.triviaPosition (natBytes (pre ++ (gap ++ rest))) (pre.length + 1) =
      pre.length + gap.length + 1 := by
  have scan : triviaEnd (natBytes (gap ++ rest)) = natBytes rest := trivia h
  have suffix : Cursor.remaining (natBytes (pre ++ (gap ++ rest))) (pre.length + 1) =
      natBytes (gap ++ rest) := by
    simp only [Cursor.remaining, Nat.add_sub_cancel, natBytes, List.map_append]
    rw [List.drop_left' (by simp)]
  rw [Cursor.triviaPosition, suffix, scan]
  simp only [Cursor.endPosition, natBytes, List.length_map, List.length_append]
  omega

theorem char_at (pre : Bytes) (b : UInt8) (xs : Bytes) :
    Cursor.byteAt (natBytes (pre ++ b :: xs)) (pre.length + 1) = b.toNat := by
  simp only [Cursor.byteAt, natBytes, List.map_append, List.map_cons, Nat.add_sub_cancel,
    List.getD]
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
  rfl

theorem fixed_bytes (pre raw rest : Bytes) (s : String) (word : Bool)
    (eq : raw.map fold = ascii s) (edge : Defining.boundary (ascii s) rest = true)
    (kind : word = (ascii s).head?.any part) :
    Compose.fixedAt (natBytes (pre ++ (raw ++ rest))) (pre.length + 1) s word = true := by
  have len := congrArg List.length eq
  rw [List.length_map] at len
  change (decide ((ascii s).length ≤ (natBytes (pre ++ (raw ++ rest))).length + 1 - (pre.length + 1))
    && decide (∀ i : Fin (ascii s).length,
      lowercase (Cursor.byteAt (natBytes (pre ++ (raw ++ rest))) (pre.length + 1 + i.val)) = (ascii s)[i.val])
    && (!word || decide (pre.length + 1 + (ascii s).length > (natBytes (pre ++ (raw ++ rest))).length)
      || !identifierCharacter (Cursor.byteAt (natBytes (pre ++ (raw ++ rest))) (pre.length + 1 + (ascii s).length)))) = true
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨⟨by simp only [natBytes, List.length_map, List.length_append]; omega, ?_⟩, ?_⟩
  · intro i
    have h : i.val < raw.length := by rw [len]; exact i.isLt
    have read : Cursor.byteAt (natBytes (pre ++ (raw ++ rest))) (pre.length + 1 + i.val) =
        raw[i.val].toNat := by
      simp only [Cursor.byteAt, natBytes, List.getD, List.getElem?_map]
      rw [show pre.length + 1 + i.val - 1 = pre.length + i.val by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left h, getElem?_pos raw _ h]
      rfl
    rw [read]
    have agree := congrArg (fun x : Defining.Word => x[i.val]?) eq
    rw [List.getElem?_map, getElem?_pos raw _ h, getElem?_pos (ascii s) _ i.isLt] at agree
    exact Option.some.inj agree
  · subst word
    cases rest with
    | nil => simp only [natBytes, List.length_map, List.length_append, List.length_nil]
             rw [decide_eq_true (by omega : pre.length + 1 + (ascii s).length >
               pre.length + (raw.length + 0))]
             simp
    | cons b xs =>
      have cut : pre.length + 1 + (ascii s).length = (pre ++ raw).length + 1 := by
        rw [List.length_append]; omega
      rw [cut, ← List.append_assoc, char_at]
      have relation : identifierCharacter b.toNat = part b.toNat := by
        apply Bool.eq_iff_iff.mpr
        simp [identifierCharacter, part, or_assoc]
      rw [relation]
      simp only [Defining.boundary, List.head?_cons, Option.any_some] at edge
      cases isWord : (ascii s).head?.any part
      · simp
      · rw [isWord] at edge
        simp at edge
        simp [edge]

theorem fixed {k tail rows} (h : Layout k tail rows) {i : Nat} {s : String} {word : Bool}
    (token : (Defining.tokens k)[i]? = some (Defining.ascii s))
    (kind : word = (Defining.ascii s).head?.any Defining.part) :
    Compose.fixedAfter ((bytes tail rows).map UInt8.toNat) (cursor rows i) s word =
      cursor rows (i+1) := by
  rw [← h.words] at token
  obtain ⟨pre, a, rest, eq, f, e, g, spellingEq, _, edge⟩ := at_token h.gaps token
  have n := congrArg List.length spellingEq
  simp only [spelling, ascii, List.length_map] at n
  change Compose.fixedAfter (natBytes (bytes tail rows)) _ _ _ = _
  rw [eq, f, e, Compose.fixedAfter, ite_eq_right (by omega), skip_at pre a.gap _ g]
  have matched := fixed_bytes (pre ++ a.gap) a.raw rest s word spellingEq edge kind
  rw [List.length_append, List.append_assoc] at matched
  rw [ite_eq_left matched]
  omega

end Silver.Gaps
