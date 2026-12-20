import Silver.ReportMatch

/-! Isolated #702 experiment. The cursor counts consumed bytes. -/
namespace Silver.Defining
open Silver.ReportMatch

abbrev Word := List Nat

def ascii (s : String) : Word := s.toList.map Char.toNat

def eol (b : UInt8) : Bool := b == 13 || b == 10

def space (b : UInt8) : Bool := b == 32 || b == 9 || eol b

def allowed (b : UInt8) : Bool := space b || (32 ≤ b && b ≤ 126)

def pair (b : UInt8) (xs : Bytes) : Bool := b == 45 && xs.head? == some 45

def part (n : Nat) : Bool :=
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || (48 ≤ n && n ≤ 57) || n == 95

def boundary (w : Word) (after : Bytes) : Bool :=
  !(w.head?.any part && after.head?.any (fun b => part b.toNat))

/-- Maximal trivia. A comment can end at EOF. Only a nontrivia byte can stop a nonempty gap scan. -/
inductive Gap : Bool → Bytes → Bytes → Prop where
  | eof (mode) : Gap mode [] []
  | stop {b xs} : space b = false → pair b xs = false → Gap false (b :: xs) (b :: xs)
  | white {b xs ys} : space b = true → Gap false xs ys → Gap false (b :: xs) ys
  | start {b xs ys} : space b = false → pair b xs = true →
      Gap true xs ys → Gap false (b :: xs) ys
  | inside {b xs ys} : Gap (!eol b) xs ys → Gap true (b :: xs) ys

def skip : Bool → Bytes → Bytes
  | _, [] => []
  | true, b :: xs => skip (!eol b) xs
  | false, b :: xs =>
      if space b then skip false xs
      else if pair b xs then skip true xs else b :: xs

theorem skip_sound (mode : Bool) (xs : Bytes) : Gap mode xs (skip mode xs) := by
  induction xs generalizing mode with
  | nil => exact .eof _
  | cons b xs ih =>
    cases mode with
    | true => exact .inside (ih _)
    | false =>
      rw [skip]
      cases hw : space b with
      | true => exact .white hw (ih _)
      | false =>
        cases hp : pair b xs with
        | true => exact .start hw hp (ih _)
        | false => exact .stop hw hp

theorem skip_complete {mode xs ys} (h : Gap mode xs ys) : skip mode xs = ys := by
  induction h with
  | eof mode => cases mode <;> rfl
  | stop hw hp => simp [skip, hw, hp]
  | white hw _ ih => simp [skip, hw, ih]
  | start hw hp _ ih => simp [skip, hw, hp, ih]
  | inside _ ih => exact ih

theorem gap_before {mode xs ys} (h : Gap mode xs ys) : ∃ pre, xs = pre ++ ys := by
  induction h with
  | eof | stop => exact ⟨[], rfl⟩
  | @white b _ _ _ _ ih | @start b _ _ _ _ _ ih | @inside b _ _ _ ih =>
    obtain ⟨pre, eq⟩ := ih
    exact ⟨b :: pre, by rw [eq]; rfl⟩

/-- Every byte before the line break, even a whole plausible declaration,
    stays inside a comment. The second hyphen also takes this branch. -/
theorem comment_body (body rest : Bytes) (h : ∀ b ∈ body, eol b = false) :
    skip true (body ++ rest) = skip true rest := by
  induction body with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, skip, h b (by simp)]
    exact ih (fun x hx => h x (by simp [hx]))

theorem comment_pair (xs : Bytes) : skip false (45 :: 45 :: xs) = skip true xs := by
  rw [skip]
  simp only [show space 45 = false by decide, show pair 45 (45 :: xs) = true by rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [skip]
  rfl

/-- The one-based occurrence in the full input of a token beginning at rest. -/
def locate (size : Nat) (rest : Bytes) (w : Word) : Span :=
  ⟨size - rest.length + 1, w.length⟩

/-- A lexical derivation splits the entire input into maximal gaps and
    nonempty lexemes. The base case includes the trailing gap. -/
inductive Lexes (size : Nat) : List Word → Bytes → List Span → Prop where
  | done {xs} : Gap false xs [] → Lexes size [] xs []
  | step {xs actual rest w ws ps} :
      Gap false xs (actual ++ rest) → 0 < w.length → actual.map fold = w →
      boundary w rest = true → Lexes size ws rest ps →
      Lexes size (w :: ws) xs (locate size (actual ++ rest) w :: ps)

def scan (size : Nat) : List Word → Bytes → Option (List Span)
  | [], xs => if skip false xs = [] then some [] else none
  | w :: ws, xs =>
    let clean := skip false xs
    let rest := clean.drop w.length
    if 0 < w.length ∧ (clean.take w.length).map fold = w ∧ boundary w rest = true then
      (scan size ws rest).map (fun ps => locate size clean w :: ps)
    else none

theorem scan_sound {size ws xs ps} (h : scan size ws xs = some ps) :
    Lexes size ws xs ps := by
  induction ws generalizing xs ps with
  | nil =>
    simp only [scan] at h
    split at h
    · rename_i endOf
      cases h
      exact .done (endOf ▸ skip_sound false xs)
    · contradiction
  | cons w ws ih =>
    simp only [scan] at h
    split at h
    · rename_i ok
      obtain ⟨pos, eq, fin⟩ := ok
      obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp h
      have gap : Gap false xs
          ((skip false xs).take w.length ++ (skip false xs).drop w.length) := by
        rw [List.take_append_drop]
        exact skip_sound false xs
      have step := Lexes.step gap pos eq fin (ih rest)
      rwa [List.take_append_drop] at step
    · contradiction

theorem scan_complete {size ws xs ps} (h : Lexes size ws xs ps) :
    scan size ws xs = some ps := by
  induction h with
  | done g => simp [scan, skip_complete g]
  | step g pos eq fin _ ih =>
    have len := congrArg List.length eq
    rw [List.length_map] at len
    simp only [scan, skip_complete g, List.take_left' len, List.drop_left' len,
      eq, pos, fin, and_self, ↓reduceIte, ih, Option.map_some]

theorem unique_spans {size ws xs ps qs}
    (h : Lexes size ws xs ps) (k : Lexes size ws xs qs) : ps = qs :=
  Option.some.inj ((scan_complete h).symm.trans (scan_complete k))

theorem after_cursor {n ws xs ps} (h : Lexes n ws xs ps) :
    ∀ p ∈ ps, n < xs.length + p.first := by
  induction h with
  | done _ => simp
  | @step xs actual rest w ws ps gap _ _ _ _ ih =>
    obtain ⟨pre, eq⟩ := gap_before gap
    intro p hp
    rw [eq, List.length_append]
    rcases List.mem_cons.mp hp with rfl | later
    · simp only [locate]
      omega
    · have bound := ih p later
      rw [List.length_append]
      omega

def Occurs (src : Bytes) (w : Word) (p : Span) : Prop :=
  Fits p src.length ∧ p.count = w.length ∧ (slice src p).map fold = w

theorem split_occurs {src pre actual rest : Bytes} {w : Word}
    (eq : src = pre ++ (actual ++ rest)) (pos : 0 < w.length) (same : actual.map fold = w) :
    Occurs src w (locate src.length (actual ++ rest) w) := by
  have len := congrArg List.length same
  rw [List.length_map] at len
  rw [eq]
  simp only [Occurs, locate, List.length_append, Nat.add_sub_cancel, slice,
    List.drop_left, List.take_left' len]
  refine ⟨?_, trivial, same⟩
  simp only [Fits]
  omega

/-- Every token has its original bytes and precedes every later token.
    The auxiliary list of spans is never supplied by a caller. -/
theorem occurrence {src xs : Bytes} {ws ps} (h : Lexes src.length ws xs ps)
    (earlier : ∃ pre, src = pre ++ xs) {i : Nat} {word : Word} (atWord : ws[i]? = some word) :
    ∃ p, ps[i]? = some p ∧ Occurs src word p ∧
      ∀ j q, i < j → ps[j]? = some q → p.first + p.count ≤ q.first := by
  induction h generalizing i word with
  | done _ => simp at atWord
  | @step xs actual rest w ws ps gap pos same _ tail ih =>
    obtain ⟨past, hp⟩ := earlier
    obtain ⟨junk, hg⟩ := gap_before gap
    have whole : src = (past ++ junk) ++ (actual ++ rest) := by
      rw [hp, hg, List.append_assoc]
    cases i with
    | zero =>
      have eq : w = word := Option.some.inj atWord
      subst word
      refine ⟨_, rfl, split_occurs whole pos same, ?_⟩
      intro j q hj hq
      cases j with
      | zero => omega
      | succ j =>
        rw [List.getElem?_cons_succ] at hq
        have later := after_cursor tail q (List.mem_of_getElem? hq)
        have len := congrArg List.length same
        rw [List.length_map] at len
        have size := congrArg List.length whole
        simp only [List.length_append] at size
        simp only [locate, List.length_append]
        omega
    | succ i =>
      have pastRest : ∃ pre, src = pre ++ rest :=
        ⟨past ++ junk ++ actual, by rw [whole, List.append_assoc (past ++ junk)]⟩
      rw [List.getElem?_cons_succ] at atWord
      obtain ⟨p, endP, ok, order⟩ := ih pastRest atWord
      refine ⟨p, endP, ok, ?_⟩
      intro j q hj hq
      cases j with
      | zero => omega
      | succ j => exact order j q (by omega) hq

inductive Template where
  | updateX | updateSum | stepX | stepSum
  deriving DecidableEq

open Template

def choices : List Template := [updateX, updateSum, stepX, stepSum]

def routineName : Template → String
  | updateX | updateSum => "update"
  | stepX | stepSum => "step"

def formalName : Template → String
  | updateX | stepX => "x"
  | updateSum | stepSum => "sum"

def tokens (k : Template) : List Word :=
  let p := routineName k
  let f := formalName k
  ["with", "silver_io", ";", "procedure", "main", "is",
   "pragma", "spark_mode", "(", "on", ")", ";",
   "subtype", "small", "is", "integer", "range", "0", "..", "9", ";",
   "procedure", p, "(", f, ":", "in", "out", "small", ")", "is", "begin",
   "if", f, "<", "9", "then", f, ":=", "(", f, "+", "1", ")", ";", "end", "if", ";",
   "end", p, ";", "value", ":", "small", ":=", "1", ";", "begin",
   p, "(", "value", ")", ";", "end", "main", ";"].map ascii

/-- List indices in the proof are zero based. Source positions are one based. -/
theorem slots (k : Template) :
    (tokens k).length = 66 ∧
    (tokens k)[21]? = some (ascii "procedure") ∧
    (tokens k)[22]? = some (ascii (routineName k)) ∧
    (tokens k)[24]? = some (ascii (formalName k)) ∧
    (tokens k)[26]? = some (ascii "in") ∧ (tokens k)[27]? = some (ascii "out") ∧
    (tokens k)[33]? = some (ascii (formalName k)) ∧
    (tokens k)[37]? = some (ascii (formalName k)) ∧
    (tokens k)[40]? = some (ascii (formalName k)) ∧
    (tokens k)[49]? = some (ascii (routineName k)) ∧
    (tokens k)[58]? = some (ascii (routineName k)) := by
  repeat' first | apply And.intro | rfl

theorem name_limits (k : Template) :
    (ascii (routineName k)).length ≤ 6 ∧ (ascii (formalName k)).length ≤ 3 := by
  cases k <;> decide

def Parsed (src : Bytes) (k : Template) (ps : List Span) :=
  Lexes src.length (tokens k) src ps

theorem procedure_occurrence {src k ps} (h : Parsed src k ps) :
    ∃ p, ps[22]? = some p ∧ Occurs src (ascii (routineName k)) p ∧
      ∀ j q, 22 < j → ps[j]? = some q → p.first + p.count ≤ q.first :=
  occurrence h ⟨[], rfl⟩ (slots k).2.2.1

theorem formal_occurrence {src k ps} (h : Parsed src k ps) :
    ∃ p, ps[24]? = some p ∧ Occurs src (ascii (formalName k)) p ∧
      ∀ j q, 24 < j → ps[j]? = some q → p.first + p.count ≤ q.first :=
  occurrence h ⟨[], rfl⟩ (slots k).2.2.2.1


/-- Matching the first token fixes both its first folded byte and the next input. -/
theorem front {n w ws xs ps} (h : Lexes n (w :: ws) xs ps) :
    w.head? = (skip false xs).head?.map fold ∧
    ∃ qs, Lexes n ws ((skip false xs).drop w.length) qs := by
  cases h with
  | @step _ actual rest _ _ qs g pos same _ tail =>
    have width := congrArg List.length same
    rw [List.length_map] at width
    rw [skip_complete g, List.drop_left' width]
    refine ⟨?_, qs, tail⟩
    cases actual with
    | nil => simp at width; omega
    | cons => rw [← same]; rfl

theorem first_agree {n ws vs xs ps qs i a b}
    (h : Lexes n ws xs ps) (k : Lexes n vs xs qs)
    (pre : ws.take i = vs.take i) (ha : ws[i]? = some a) (hb : vs[i]? = some b) :
    a.head? = b.head? := by
  induction i generalizing ws vs xs ps qs with
  | zero =>
    cases ws with
    | nil => contradiction
    | cons w _ =>
      cases vs with
      | nil => contradiction
      | cons v _ =>
        have wa : w = a := Option.some.inj ha
        have vb : v = b := Option.some.inj hb
        rw [← wa, ← vb]
        exact (front h).1.trans (front k).1.symm
  | succ i ih =>
    cases ws with
    | nil => simp at ha
    | cons w _ =>
      cases vs with
      | nil => simp at hb
      | cons v _ =>
        simp only [List.take_succ_cons, List.cons.injEq] at pre
        obtain ⟨same, earlier⟩ := pre
        subst v
        obtain ⟨_, hp⟩ := (front h).2
        obtain ⟨_, hq⟩ := (front k).2
        exact ih hp hq earlier ha hb

theorem routine_distinct (k l : Template) :
    (ascii (routineName k)).head? = (ascii (routineName l)).head? →
    routineName k = routineName l := by
  cases k <;> cases l <;> decide

theorem names_distinct (k l : Template) : routineName k = routineName l →
    (ascii (formalName k)).head? = (ascii (formalName l)).head? → k = l := by
  cases k <;> cases l <;> decide

theorem template_unique {src k l ps qs} (h : Parsed src k ps) (g : Parsed src l qs) :
    k = l := by
  have a : (tokens k).take 22 = (tokens l).take 22 := rfl
  have same := routine_distinct k l
    (first_agree h g a (slots k).2.2.1 (slots l).2.2.1)
  have b : (tokens k).take 24 = (tokens l).take 24 := by
    unfold tokens
    rw [same]
    rfl
  exact names_distinct k l same
    (first_agree h g b (slots k).2.2.2.1 (slots l).2.2.2.1)

/-- Position after skipping trivia, as a count of consumed bytes. -/
def pos (src : Bytes) (used : Nat) := src.length - (skip false (src.drop used)).length

theorem pos_bounds (src : Bytes) {used : Nat} (inside : used ≤ src.length) :
    used ≤ pos src used ∧ pos src used ≤ src.length ∧
      src.drop (pos src used) = skip false (src.drop used) := by
  obtain ⟨junk, eq⟩ := gap_before (skip_sound false (src.drop used))
  have len := congrArg List.length eq
  rw [List.length_drop, List.length_append] at len
  have next : pos src used = used + junk.length := by unfold pos; omega
  refine ⟨by omega, by omega, ?_⟩
  rw [next, ← List.drop_drop]
  exact (congrArg (List.drop junk.length) eq).trans List.drop_left

/-- Native token comparison at consumed position p, with one test per byte. -/
def tests (src : Bytes) (p : Nat) (w : Word) : Bool :=
  decide (0 < w.length ∧ w.length ≤ src.length - p) &&
  (List.range w.length).all (fun i => (src[p + i]?).map fold == w[i]?) &&
  boundary w (src.drop (p + w.length))

theorem token_iff (src : Bytes) (p : Nat) (w : Word) :
    ((src.drop p).take w.length).map fold = w ↔
    w.length ≤ src.length - p ∧
      ∀ i < w.length, (src[p + i]?).map fold = w[i]? := by
  constructor
  · intro eq
    have len := congrArg List.length eq
    rw [List.length_map, List.length_take, List.length_drop] at len
    refine ⟨by omega, ?_⟩
    intro i hi
    have atI := congrArg (fun xs : Word => xs[i]?) eq
    simp only [List.getElem?_map, List.getElem?_take_of_lt hi, List.getElem?_drop] at atI
    exact atI
  · rintro ⟨len, each⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < w.length
    · rw [List.getElem?_map, List.getElem?_take_of_lt hi, List.getElem?_drop, each i hi]
    · rw [getElem?_neg _ _ (by rw [List.length_map, List.length_take]; omega),
          getElem?_neg w i hi]

theorem tests_iff (src : Bytes) (p : Nat) (w : Word) :
    tests src p w = true ↔ 0 < w.length ∧ ((src.drop p).take w.length).map fold = w ∧
      boundary w (src.drop (p + w.length)) = true := by
  rw [token_iff]
  simp [tests, List.mem_range, and_assoc]

def cursorScan (src : Bytes) (used : Nat) : List Word → Option (List Span)
  | [] => if pos src used = src.length then some [] else none
  | w :: ws =>
    let p := pos src used
    if tests src p w then
      (cursorScan src (p + w.length) ws).map (fun ps => ⟨p + 1, w.length⟩ :: ps)
    else none

theorem cursor_eq (src : Bytes) (ws : List Word) {used : Nat} (inside : used ≤ src.length) :
    cursorScan src used ws = scan src.length ws (src.drop used) := by
  induction ws generalizing used with
  | nil =>
    obtain ⟨_, hi, rest⟩ := pos_bounds src inside
    have endOf : skip false (src.drop used) = [] ↔ pos src used = src.length := by
      rw [← rest, List.drop_eq_nil_iff]
      omega
    simp only [cursorScan, scan, endOf]
  | cons w ws ih =>
    obtain ⟨_, hi, rest⟩ := pos_bounds src inside
    have place : locate src.length (src.drop (pos src used)) w =
        ⟨pos src used + 1, w.length⟩ := by
      unfold locate
      rw [List.length_drop, Nat.sub_sub_self hi]
    simp only [cursorScan, scan, tests_iff, ← rest, List.drop_drop, place]
    split
    · rename_i ok
      have fit := ((token_iff _ _ _).mp ok.2.1).1
      rw [ih (by omega)]
    · rfl

def choose (src : Bytes) : List Template → Option (Template × List Span)
  | [] => none
  | k :: ks =>
    match cursorScan src 0 (tokens k) with
    | some ps => some (k, ps)
    | none => choose src ks

/-- Earlier choices cannot shadow a different successful parse. -/
theorem choose_iff (src : Bytes) (ks : List Template) (k : Template) (ps : List Span) :
    choose src ks = some (k, ps) ↔ k ∈ ks ∧ Parsed src k ps := by
  induction ks with
  | nil => simp [choose]
  | cons l ls ih =>
    rw [choose, cursor_eq src _ (Nat.zero_le _), List.drop_zero, List.mem_cons]
    cases trial : scan src.length (tokens l) src with
    | none =>
      change choose src ls = some (k, ps) ↔ _
      rw [ih]
      constructor
      · exact fun ⟨mem, ok⟩ => ⟨Or.inr mem, ok⟩
      · rintro ⟨eq | mem, ok⟩
        · subst k
          have bad := scan_complete ok
          rw [trial] at bad
          contradiction
        · exact ⟨mem, ok⟩
    | some qs =>
      have first : Parsed src l qs := scan_sound trial
      change some (l, qs) = some (k, ps) ↔ _
      constructor
      · intro h
        cases h
        exact ⟨Or.inl rfl, first⟩
      · rintro ⟨_, ok⟩
        have same := template_unique first ok
        subst k
        rw [unique_spans first ok]

inductive UnitOwner where | main
inductive Mode where | inputOutput

structure Metadata where
  unitOwner : UnitOwner
  procedureOrder : Nat
  formalOwner : Nat
  formalOrder : Nat
  mode : Mode
  routine : Span
  parameter : Span

def entry (p f : Span) : Metadata := ⟨.main, 1, 1, 1, .inputOutput, p, f⟩

def capture (ps : List Span) : Option Metadata := do
  let p ← ps[22]?
  let f ← ps[24]?
  pure (entry p f)

def read (src : Bytes) : Option Metadata :=
  if src.all allowed then (choose src choices).bind (fun r => capture r.2)
  else none

theorem read_of {src k ps p f} (ok : src.all allowed = true) (h : Parsed src k ps)
    (hp : ps[22]? = some p) (hf : ps[24]? = some f) : read src = some (entry p f) := by
  have mem : k ∈ choices := by cases k <;> simp [choices]
  have found := (choose_iff src choices k ps).mpr ⟨mem, h⟩
  simp [read, ok, found, capture, hp, hf]

/-- Full-input characterization of the returned declaration, including both
    defining occurrences, owner, declaration order and formal mode. -/
theorem read_iff (src : Bytes) (m : Metadata) :
    read src = some m ↔ src.all allowed = true ∧
      ∃ k ps p f, Parsed src k ps ∧ ps[22]? = some p ∧ ps[24]? = some f ∧
        m = entry p f := by
  constructor
  · intro found
    cases valid : src.all allowed with
    | false => simp [read, valid] at found
    | true =>
      cases choice : choose src choices with
      | none => simp [read, choice] at found
      | some result =>
        obtain ⟨k, ps⟩ := result
        have h := ((choose_iff src choices k ps).mp choice).2
        obtain ⟨p, hp, _⟩ := procedure_occurrence h
        obtain ⟨f, hf, _⟩ := formal_occurrence h
        exact ⟨rfl, k, ps, p, f, h, hp, hf, Option.some.inj
          (found.symm.trans (read_of valid h hp hf))⟩
  · rintro ⟨ok, k, ps, p, f, h, hp, hf, rfl⟩
    exact read_of ok h hp hf

theorem read_exists_iff (src : Bytes) :
    (∃ m, read src = some m) ↔ src.all allowed = true ∧ ∃ k ps, Parsed src k ps := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨ok, k, ps, _, _, h, _⟩ := (read_iff src m).mp hm
    exact ⟨ok, k, ps, h⟩
  · rintro ⟨ok, k, ps, h⟩
    obtain ⟨p, hp, _⟩ := procedure_occurrence h
    obtain ⟨f, hf, _⟩ := formal_occurrence h
    exact ⟨_, read_of ok h hp hf⟩

/-- Every later occurrence begins strictly after the last byte of the definition.
    In particular, a call or closing name cannot be its source position. -/
theorem metadata_bounds {src m} (found : read src = some m) :
    ∃ k ps, Parsed src k ps ∧
      Occurs src (ascii (routineName k)) m.routine ∧
      Occurs src (ascii (formalName k)) m.parameter ∧
      m.routine.count ≤ 6 ∧ m.parameter.count ≤ 3 ∧
      m.routine.first + m.routine.count ≤ m.parameter.first ∧
      ∀ j q, 24 < j → ps[j]? = some q →
        m.routine.first < q.first ∧ m.parameter.first < q.first := by
  obtain ⟨_, k, ps, p, f, h, hp, hf, rfl⟩ := (read_iff src m).mp found
  obtain ⟨a, ha, procOk, procOrder⟩ := procedure_occurrence h
  obtain ⟨b, hb, formalOk, formalOrder⟩ := formal_occurrence h
  have pa := Option.some.inj (hp.symm.trans ha)
  have fb := Option.some.inj (hf.symm.trans hb)
  subst a b
  have pPos := procOk.1.2.2.1
  have fPos := formalOk.1.2.2.1
  have order := procOrder 24 f (by decide) hf
  refine ⟨k, ps, h, procOk, formalOk, ?_, ?_, order, ?_⟩
  · change p.count ≤ 6
    rw [procOk.2.1]
    exact (name_limits k).1
  · change f.count ≤ 3
    rw [formalOk.2.1]
    exact (name_limits k).2
  intro j q later slot
  have right := formalOrder j q later slot
  change p.first < q.first ∧ f.first < q.first
  omega

/-- Original is the caller's exact retained producer input. No saved
    procedure name or caller-supplied source position enters the match. -/
def Bound (original current text : Bytes) (tag : Nat) (field : Span) : Prop :=
  original = current ∧ ∃ m, read current = some m ∧
    Spells current text tag ⟨tag, m.routine⟩ field

theorem rejects_stale {original current : Bytes} (text : Bytes) (tag : Nat) (field : Span)
    (changed : original ≠ current) : ¬ Bound original current text tag field :=
  fun h => changed h.1

/-- Composition with the #699 comparison on a preserved raw field.
    Both the source and the raw field may have arbitrary finite lengths. -/
theorem bound_iff_raw (original current : Bytes) (tag : Nat)
    {text raw : Bytes} {field rawField : Span} (keep : Preserved text raw field rawField) :
    Bound original current text tag field ↔ original = current ∧ original.all allowed = true ∧
      ∃ k ps p, Parsed original k ps ∧ ps[22]? = some p ∧
        Raw original raw tag ⟨tag, p⟩ rawField := by
  constructor
  · rintro ⟨rfl, m, found, hit⟩
    obtain ⟨ok, k, ps, p, f, h, hp, _, rfl⟩ := (read_iff _ _).mp found
    exact ⟨rfl, ok, k, ps, p, h, hp, (projected_iff_raw _ _ ⟨tag, p⟩ keep).mp hit⟩
  · rintro ⟨rfl, ok, k, ps, p, h, hp, hit⟩
    obtain ⟨f, hf, _⟩ := formal_occurrence h
    exact ⟨rfl, entry p f, read_of ok h hp hf,
      (projected_iff_raw _ _ ⟨tag, p⟩ keep).mpr hit⟩

end Silver.Defining
