module

public import Silver.ProtectedWhyTheory
public import Silver.ProtectedWhySpelling

@[expose] public section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why

/-- Field addresses in the serialized Why tree. The fields are zero
based, with 10 denoting any later field. Neither receipt flags nor
registration, cardinality or goal validity enter the address rules. -/
inductive Address (s : Scope) (t : Token) : Scope → List Notice → Prop
  | openNode : (t.mark = .leftArray ∨ t.mark = .leftObject) → s.depth < 9223372036854775807 →
      Address s t s.enter (if s.depth = 2 then [.beginTheory] else [])
  | closeNode : (t.mark = .rightArray ∨ t.mark = .rightObject) → 0 < s.depth →
      Address s t {s with depth := s.depth - 1}
        (if s.depth = 3 then [.endTheory (s.theoryTag && s.mainTheory)] else [])
  | separator : t.mark = .comma → Address s t s.next []
  | text (w : Word) : t = .quoted w → Address s t (s.see w) []
  | number (w : Word) : t = .number w → Address s t s []
  | other (c : Nat) : t = .punctuation c → t.mark = .other → Address s t s []

theorem Address.visit {s t next ns} (h : Address s t next ns) : s.visit t = (next, ns) := by
  cases h with
  | openNode kind small => rcases kind with eq | eq <;> simp only [Scope.visit, eq, Nat.ne_of_lt small, ↓reduceIte]
  | closeNode kind positive =>
    rcases kind with eq | eq <;> simp only [Scope.visit, eq, Nat.ne_of_gt positive, ↓reduceIte]
  | separator eq => simp only [Scope.visit, eq]
  | number w eq => subst t; rfl
  | other c eq ignored => subst t; simp only [Scope.visit, ignored]
  | text w eq =>
    subst t
    unfold Scope.visit
    generalize kind : (Token.quoted w).mark = m
    simp only [Token.mark] at kind
    repeat' split at kind
    all_goals subst m <;> rfl

/-- Each position of the assertion, location and label header consumes
one token. Location words are kept verbatim, even when they designate a
different file. Other subtrees and incomplete prefixes supply no group. -/
inductive Header (s : Cursor) (t : Token) : Cursor → List Notice → Prop
  | file (w : Word) : pattern[s.matched]? = some .mainFile → t = .quoted w →
      s.matched + 1 < pattern.length →
      Header s t {s with file := w, matched := s.matched + 1} []
  | line (w : Word) : pattern[s.matched]? = some .lineNumber → t = .number w →
      s.matched + 1 < pattern.length →
      Header s t {s with line := w, matched := s.matched + 1} []
  | literal (m : Mark) : pattern[s.matched]? = some m → m ≠ .mainFile → m ≠ .lineNumber →
      t.mark = m → s.matched + 1 < pattern.length →
      Header s t {s with matched := s.matched + 1} []
  | labels : pattern[s.matched]? = some .leftArray → t.mark = .leftArray →
      s.matched + 1 = pattern.length → s.scope.inBody = true →
      Header s t {s with matched := 0, labelsDepth := s.scope.depth} [.beginLabels ⟨s.file, s.line⟩]
  | outside : pattern[s.matched]? = some .leftArray → t.mark = .leftArray →
      s.matched + 1 = pattern.length → s.scope.inBody = false →
      Header s t {s with matched := 0} []
  | unrelated (m : Mark) : pattern[s.matched]? = some m → t.mark ≠ m →
      (m = .mainFile → ∀ w, t ≠ .quoted w) →
      (m = .lineNumber → ∀ w, t ≠ .number w) →
      Header s t {s with matched := if t.mark == .leftArray then 1 else 0} []

private theorem fixed {s : Cursor} {t : Token} {m : Mark} (atMark : pattern[s.matched]? = some m)
    (file : m = .mainFile → ∀ w, t ≠ .quoted w) (line : m = .lineNumber → ∀ w, t ≠ .number w) :
    s.matching t =
      if t.mark == m then
        if s.matched + 1 = pattern.length then
          if s.scope.inBody then
            ({s with matched := 0, labelsDepth := s.scope.depth}, [.beginLabels ⟨s.file, s.line⟩])
          else ({s with matched := 0}, [])
        else ({s with matched := s.matched + 1}, [])
      else ({s with matched := if t.mark == .leftArray then 1 else 0}, []) := by
  unfold Cursor.matching
  simp only [atMark, Option.getD_some]
  split
  · exact False.elim (file rfl _ rfl)
  · exact False.elim (line rfl _ rfl)
  · rfl

theorem Header.visit {s t next ns} (h : Header s t next ns) : s.matching t = (next, ns) := by
  cases h with
  | file w pos eq small | line w pos eq small =>
    subst t
    simp only [Cursor.matching, pos, Option.getD_some, Nat.ne_of_lt small, ↓reduceIte]
  | literal m pos f l same small =>
    rw [fixed pos (fun eq => (f eq).elim) (fun eq => (l eq).elim)]
    simp only [same, beq_self_eq_true, Nat.ne_of_lt small, ↓reduceIte]
  | labels pos mark last active | outside pos mark last active =>
    simp only [Cursor.matching, pos, Option.getD_some, mark, beq_self_eq_true, last, active, Bool.false_eq_true, ↓reduceIte]
  | unrelated m pos diff f l =>
    rw [fixed pos f l]
    simp only [beq_iff_eq, diff, ↓reduceIte]

inductive Placement (s : Cursor) (t : Token) : Cursor → List Notice → Prop
  | body {next ns} : s.labelsDepth = 0 → Header s t next ns → Placement s t next ns
  | close : s.labelsDepth ≠ 0 → t.mark = .rightArray → s.scope.depth < s.labelsDepth →
      Placement s t {s with labelsDepth := 0} [.endLabels]
  | member (w : Word) : s.labelsDepth ≠ 0 → t = .quoted w → s.scope.depth = s.labelsDepth →
      Placement s t s [.label w]
  | nested : s.labelsDepth ≠ 0 → s.labelsDepth ≤ s.scope.depth →
      (∀ w, t = .quoted w → s.scope.depth ≠ s.labelsDepth) → Placement s t s []

/-- Number every token by its structural address and place each assertion
header at that address. In particular the producer cannot omit arbitrary
parts of a file when describing the eligible groups. -/
inductive Layout : Cursor → List Token → List Notice → Prop
  | done {s} : s.scope.depth = 0 → s.labelsDepth = 0 → Layout s [] []
  | more {s t scope first next here rest later} :
      Address s.scope t scope first → Placement {s with scope} t next here →
      Layout next rest later → Layout s (t :: rest) ((first ++ here) ++ later)

private theorem placed {s : Cursor} {t scope first next here}
    (frame : Address s.scope t scope first) (role : Placement {s with scope} t next here) :
    s.visit t = (next, first ++ here) := by
  simp only [Cursor.visit, frame.visit]
  cases role with
  | body absent header =>
    change s.labelsDepth = 0 at absent
    rw [header.visit]
    simp [absent]
  | close positive mark small =>
    change s.labelsDepth ≠ 0 at positive
    change scope.depth < s.labelsDepth at small
    simp [positive, mark, small]
  | member w positive eq same =>
    change s.labelsDepth ≠ 0 at positive
    change scope.depth = s.labelsDepth at same
    subst t
    simp [positive, same]
  | nested positive bound notWord =>
    change s.labelsDepth ≠ 0 at positive
    change s.labelsDepth ≤ scope.depth at bound
    cases t with
    | quoted w =>
      have ne : scope.depth ≠ s.labelsDepth := notWord w rfl
      simp [positive, Nat.not_lt.mpr bound, ne]
    | number | punctuation => simp [positive, Nat.not_lt.mpr bound]

theorem Layout.exact {s ts events} (rows : Layout s ts events) : notices s ts = events := by
  induction rows with
  | done => rfl
  | more frame role _ ih => simp only [notices, placed frame role, ih]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
