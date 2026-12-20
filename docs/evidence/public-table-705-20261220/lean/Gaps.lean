import Silver.Defining

/-! Independent trivia changes for the #702 grammar. -/
namespace Silver.Gaps
open ReportMatch Defining

structure Piece where
  gap : Bytes
  raw : Bytes

abbrev Rows := List Piece

def bytes (tail : Bytes) : Rows → Bytes
  | [] => tail
  | a :: xs => a.gap ++ (a.raw ++ bytes tail xs)

def spelling (a : Piece) := a.raw.map fold

/-- Local conditions on a gap and the token it precedes. A gap may
    be empty wherever this preserves the next token boundary. -/
def compatible (tail : Bytes) : Rows → Prop
  | [] => Gap false tail []
  | a :: xs =>
    Gap false (bytes tail (a :: xs)) (a.raw ++ bytes tail xs) ∧
    0 < a.raw.length ∧ boundary (spelling a) (bytes tail xs) = true ∧ compatible tail xs

structure Layout (k : Template) (tail : Bytes) (rows : Rows) : Prop where
  alphabet : (bytes tail rows).all allowed = true
  gaps : compatible tail rows
  words : rows.map spelling = tokens k

def marks (used : Nat) : Rows → List Span
  | [] => []
  | a :: xs => ⟨used + a.gap.length + 1, a.raw.length⟩ ::
      marks (used + a.gap.length + a.raw.length) xs

theorem lexical {tail rows} (ok : compatible tail rows) (used : Nat) :
    Lexes (used + (bytes tail rows).length) (rows.map spelling) (bytes tail rows) (marks used rows) := by
  induction rows generalizing used with
  | nil => exact .done ok
  | cons a xs ih =>
    obtain ⟨gap, pos, boundaryOk, rest⟩ := (show _ ∧ _ ∧ _ ∧ _ from ok)
    have step := ih rest (used + a.gap.length + a.raw.length)
    have eq : used + a.gap.length + a.raw.length + (bytes tail xs).length =
        used + (bytes tail (a :: xs)).length := by simp [bytes, Nat.add_assoc]
    rw [eq] at step
    have h := Lexes.step gap (show 0 < (spelling a).length by simpa [spelling] using pos)
      rfl boundaryOk step
    have start : locate (used + (bytes tail (a :: xs)).length)
        (a.raw ++ bytes tail xs) (spelling a) = ⟨used + a.gap.length + 1, a.raw.length⟩ := by
      simp only [locate, bytes, List.length_append, spelling, List.length_map]
      rw [← Nat.add_assoc used, Nat.add_sub_cancel]
    rw [start] at h
    exact h

theorem parsed {k tail rows} (h : Layout k tail rows) : Parsed (bytes tail rows) k (marks 0 rows) := by
  have lex := lexical h.gaps 0
  rw [Nat.zero_add, h.words] at lex
  exact lex

def priorGaps (rows : Rows) (i : Nat) :=
  ((rows.take (i + 1)).map (fun a => a.gap.length)).sum

def priorBytes (rows : Rows) (i : Nat) :=
  ((rows.map Piece.raw).take i |>.map List.length).sum

theorem marked {rows : Rows} {i : Nat} {p : Span} {used : Nat}
    (atP : (marks used rows)[i]? = some p) :
    p.first = used + priorBytes rows i + priorGaps rows i + 1 ∧
    ∃ raw, (rows.map Piece.raw)[i]? = some raw ∧ p.count = raw.length ∧
      ∀ tail, ((bytes tail rows).drop (p.first - 1 - used)).take p.count = raw := by
  induction rows generalizing i used with
  | nil => simp [marks] at atP
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [marks, List.getElem?_cons_zero, Option.some.injEq] at atP
      subst p
      refine ⟨by simp [priorBytes, priorGaps], a.raw, rfl, rfl, ?_⟩
      intro tail
      simp [bytes]
    | succ i =>
      rw [marks, List.getElem?_cons_succ] at atP
      obtain ⟨first, raw, atRaw, count, value⟩ := ih atP
      refine ⟨?_, raw, atRaw, count, ?_⟩
      · simp only [priorBytes, priorGaps, List.map_cons, List.take_succ_cons,
          List.sum_cons] at first ⊢
        omega
      · intro tail
        have offset : p.first - 1 - used = a.gap.length + (a.raw.length +
            (p.first - 1 - (used + a.gap.length + a.raw.length))) := by omega
        rw [offset, bytes, ← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left]
        exact value tail

/-- The start moves by exactly the difference of preceding gap sums.
    Both slices contain the same original bytes, without case folding. -/
def Moved (left right : Rows) (u v : Bytes) (i : Nat) (p q : Span) : Prop :=
  p.first + priorGaps right i = q.first + priorGaps left i ∧ p.count = q.count ∧
  slice (bytes u left) p = slice (bytes v right) q

theorem move {left right : Rows} (same : left.map Piece.raw = right.map Piece.raw)
    {i p q} (hp : (marks 0 left)[i]? = some p) (hq : (marks 0 right)[i]? = some q)
    (u v : Bytes) : Moved left right u v i p q := by
  obtain ⟨a, x, ix, cx, sx⟩ := marked hp
  obtain ⟨b, y, iy, cy, sy⟩ := marked hq
  rw [same] at ix
  have eq := Option.some.inj (ix.symm.trans iy)
  subst y
  have pre : priorBytes left i = priorBytes right i := by rw [priorBytes, priorBytes, same]
  exact ⟨by omega, cx.trans cy.symm, (sx u).trans (sy v).symm⟩

/-- Only the original token bytes and the lexical side conditions on the
    edited file are required. Neither parser result is a hypothesis. -/
theorem transport {k u left v right} (old : Layout k u left)
    (same : left.map Piece.raw = right.map Piece.raw)
    (alphabet : (bytes v right).all allowed = true) (gaps : compatible v right) :
    ∃ p f p' f',
      read (bytes u left) = some (entry p f) ∧ read (bytes v right) = some (entry p' f') ∧
      Moved left right u v 22 p p' ∧ Moved left right u v 24 f f' := by
  have words : right.map spelling = tokens k := by
    have eq := congrArg (List.map (List.map fold)) same
    rw [List.map_map, List.map_map] at eq
    exact eq.symm.trans old.words
  have a := parsed old
  have b := parsed (show Layout k v right from ⟨alphabet, gaps, words⟩)
  obtain ⟨p, hp, _⟩ := procedure_occurrence a
  obtain ⟨f, hf, _⟩ := formal_occurrence a
  obtain ⟨p', hp', _⟩ := procedure_occurrence b
  obtain ⟨f', hf', _⟩ := formal_occurrence b
  exact ⟨p, f, p', f', read_of old.alphabet a hp hf, read_of alphabet b hp' hf',
    move same hp hp' u v, move same hf hf' u v⟩

end Silver.Gaps
