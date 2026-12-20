import Silver.LayoutLexical
import Silver.ProcedureDeclarationAdmission

namespace Silver.Gaps
open ReportMatch Defining Compose

theorem cursor_positive (rows : Rows) (i : Nat) : 0 < cursor rows i := Nat.succ_pos _

theorem mark_after {rows : Rows} {p : Span} {i used}
    (slot : (marks used rows)[i]? = some p) : used + cursor rows (i+1) = p.first + p.count := by
  induction rows generalizing i used with
  | nil => simp [marks] at slot
  | cons a xs ih =>
    cases i with
    | zero =>
      have eq : (⟨used + a.gap.length + 1, a.raw.length⟩ : Span) = p := Option.some.inj slot
      subst p
      simp [cursor]
      omega
    | succ i =>
      rw [marks, List.getElem?_cons_succ] at slot
      have later := ih slot
      simp only [cursor, List.take_succ_cons, List.map_cons, List.sum_cons] at later ⊢
      omega

def letters (w : Defining.Word) := w.all fun c => decide (97 ≤ c ∧ c ≤ 122)

theorem letter {b : UInt8} {raw : Bytes} (ok : letters ((b :: raw).map fold) = true) :
    Named.letter b.toNat = true ∧ identifierCharacter b.toNat = true ∧ b.toNat ≠ 95 ∧
      letters (raw.map fold) = true := by
  simp only [letters, List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨?_, ?_, ?_, ok.2⟩
  all_goals
    have h := ok.1
    unfold fold at h
    try simp only [Named.letter, identifierCharacter, decide_eq_true_eq]
    split at h <;> omega

theorem name_tail (pre raw rest : Bytes) (ok : letters (raw.map fold) = true)
    (endOk : rest.head?.any (fun b => part b.toNat) = false) :
    Named.identifierTail (natBytes (pre ++ (raw ++ rest))) (pre.length + 1) false =
      pre.length + raw.length + 1 := by
  induction raw generalizing pre with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    rw [Named.identifierTail, ite_eq_left]
    · rfl
    cases rest with
    | nil => left; simp [natBytes]
    | cons b rest =>
      right
      rw [char_at]
      simp [part] at endOk
      simp [identifierCharacter]
      omega
  | cons b raw ih =>
    obtain ⟨_, ident, no, more⟩ := letter ok
    have within : pre.length + 1 ≤ (natBytes (pre ++ b :: (raw ++ rest))).length := by
      simp [natBytes]
    rw [List.cons_append, Named.identifierTail, char_at]
    simp only [Nat.not_lt.mpr within, ident, Bool.true_eq_false, or_self, and_false,
      Bool.false_eq_true, no, ↓reduceIte]
    have next := ih (pre ++ [b]) more
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_cons, List.length_nil] at next ⊢
    rw [show (b.toNat == 95) = false by simp [no], next]
    omega

theorem identifier (pre raw rest : Bytes) (positive : 0 < raw.length)
    (ok : letters (raw.map fold) = true) (endOk : rest.head?.any (fun b => part b.toNat) = false) :
    nameAfter (natBytes (pre ++ (raw ++ rest))) (pre.length + 1) =
      pre.length + raw.length + 1 := by
  cases raw with
  | nil => contradiction
  | cons b raw =>
    have start := (letter ok).1
    rw [List.cons_append, nameAfter, ite_eq_right (by omega), Named.identifierEnd,
      char_at, ite_eq_left ⟨by simp [natBytes], start⟩]
    have next := name_tail (pre ++ [b]) raw rest (letter ok).2.2.2 endOk
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_cons, List.length_nil] at next ⊢
    rw [next]
    omega

theorem name {k tail rows} (h : Layout k tail rows) {i : Nat} {s : String} {p : Span}
    (token : (Defining.tokens k)[i]? = some (Defining.ascii s))
    (kind : (Defining.ascii s).head?.any part = true) (alphabet : letters (ascii s) = true)
    (slot : (marks 0 rows)[i]? = some p) :
    let text := natBytes (bytes tail rows)
    skipAt text (cursor rows i) = p.first ∧ nameAfter text p.first = cursor rows (i+1) ∧
      cursor rows (i+1) = p.first + p.count := by
  obtain ⟨q, mark, occ, _⟩ := occurrence (parsed h) ⟨[], rfl⟩ token
  have same := Option.some.inj (slot.symm.trans mark)
  subst q
  have width := occ.2.1
  have finish := mark_after slot
  rw [Nat.zero_add] at finish
  rw [← h.words] at token
  obtain ⟨pre, a, rest, eq, f, e, g, spell, pos, edge⟩ := at_token h.gaps token
  have n := congrArg List.length spell
  simp only [spelling, List.length_map] at n
  have first : p.first = pre.length + a.gap.length + 1 := by omega
  simp only [Defining.boundary, kind, Bool.true_and, Bool.not_eq_true'] at edge
  have closed := identifier (pre ++ a.gap) a.raw rest pos (by change letters (spelling a) = true; rw [spell]; exact alphabet) edge
  rw [List.append_assoc, List.length_append] at closed
  refine ⟨?_, ?_, finish⟩
  · rw [eq, f, first, skipAt, ite_eq_right (by omega), skip_at pre a.gap _ g]
  · rw [eq, first, closed, e]

end Silver.Gaps
