module

public import Silver.ProtectedWhyNativeScope

@[expose] public section
noncomputable section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
open Code

set_option maxRecDepth 5000

/-- The raw file and line in the producer trace are erased. Scan contains
only the native selection flag and location register. -/
structure Scan where
  frame : Frame := {}
  matched : Nat := 0
  site : Site := {}
  labelsDepth : Nat := 0
  labels : Labels := {}

def Scan.of (s : Cursor) (c : Count) (p : Site) : Scan :=
  ⟨Frame.of s.scope c, s.matched, p, s.labelsDepth, c.labels⟩

/-- Main_Location holds the file test after pattern member 16 and through
the following comma. Number then refines it and writes Loc_Line. In a
label list there are no more header updates, so this test survives until
the list is closed. A mismatch makes the stale registers irrelevant. -/
structure Current (s : Cursor) (c : Count) (p : Site) : Prop where
  file : s.matched = 16 ∨ s.matched = 17 → p.main = s.file.matchesText (Tag.text .main)
  complete : 18 ≤ s.matched → p.Agrees ⟨s.file,s.line⟩
  active : s.labelsDepth ≠ 0 → p.Agrees c.location

theorem reset_current (s : Cursor) (c : Count) (p : Site) (no : s.labelsDepth = 0) (n : Nat) (small : n ≤ 1) :
    Current {s with matched := n} c p := by
  constructor <;> simp only [no, ne_eq, not_true_eq_false, false_implies] <;> intro h <;> omega

def numberCall : Expr Word (Option Nat) :=
  ⟨driver_chars% "Valid_Line := Number (Scan.Token, Packages.Max_Source_Length + 1, Scan.Loc_Line);",
    fun w => number w (4096 + 1)⟩

def lineAction : Expr (Site × Word) Site :=
  let valid : Expr (Site × Option Nat) Bool :=
    both ⟨driver_chars% "Scan.Main_Location", fun (p,_) => p.main⟩
      ⟨driver_chars% "Valid_Line", fun (_,n) => n.isSome⟩
  ⟨driver_chars% "declare\n            Valid_Line : Boolean;\n         begin\n            " ++ numberCall.text ++
    driver_chars% "\n            Scan.Main_Location := " ++ valid.text ++ driver_chars% ";\n            Fits := True;\n         end;",
   fun (p,w) =>
    let n := numberCall.run w
    ⟨valid.run (p,n), n.getD 0⟩⟩

theorem line_agrees (p : Site) (file line : Word) (selected : p.main = file.matchesText (Tag.text .main)) :
    (lineAction.run (p,line)).Agrees ⟨file,line⟩ := by
  have eq : numberCall.run line = lineNumber line := number_eq line 4097
  intro row
  simp only [Site.accepts, lineAction, both, eq, selected]
  cases lineNumber line with
  | none => simp
  | some n =>
    simp only [Option.isSome_some, Bool.and_true, Option.getD_some]
    by_cases h : row = n
    · subst n; simp
    · simp [Bool.beq_eq_decide_eq, h, Ne.symm h]

theorem quoted_main (w : Word) :
    ((Token.quoted w).mark == .mainFile) = w.matchesText (Tag.text .main) := by
  by_cases main : w.matchesText (Tag.text .main) = true
  · simp only [Word.matchesText, Bool.and_eq_true, beq_iff_eq] at main
    simp only [Token.mark, Word.matchesText, main.1, main.2]
    decide
  · simp only [Token.mark, main, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals rfl

def expectedMark : Expr Scan Mark :=
  ⟨driver_chars% "Expected : constant Mark := Pattern (Scan.Matched + 1);",
    fun s => pattern[s.matched]?.getD .other⟩

def fitsMark : Expr (Signal × Mark) Bool :=
  ⟨driver_chars% "Fits : Boolean := M = Expected;", fun (t,m) => t.mark == m⟩

def headerTest : Expr (Signal × Mark × Site) (Site × Bool) :=
  let file : Expr (Signal × Mark) Bool :=
    both ⟨driver_chars% "Expected = Main_File", fun (_,m) => m == .mainFile⟩
      ⟨driver_chars% "Scan.Quoted", fun (t,_) => t.quoted⟩
  let line : Expr (Signal × Mark) Bool :=
    both ⟨driver_chars% "Expected = Line_Number", fun (_,m) => m == .lineNumber⟩
      ⟨driver_chars% "M = Node_Number", fun (t,_) => t.mark == .nodeNumber⟩
  let select : Expr (Signal × Site) Site :=
    ⟨driver_chars% "Scan.Main_Location := M = Main_File;", fun (t,p) => {p with main := t.mark == .mainFile}⟩
  ⟨driver_chars% "elsif " ++ file.text ++ driver_chars% " then\n         " ++ select.text ++
    driver_chars% "\n         Fits := True;\n      elsif " ++ line.text ++
    driver_chars% " then\n         " ++ lineAction.text ++ driver_chars% "\n      end if;",
   fun (t,m,p) => if file.run (t,m) then (select.run (t,p),true)
     else if line.run (t,m) then (lineAction.run (p,t.token),true)
     else (p, fitsMark.run (t,m))⟩

def bodyTest : Expr Scope Bool :=
  let top : Expr Scope Bool := both (both ⟨driver_chars% "Scan.Theory_Tag", Scope.theoryTag⟩
    ⟨driver_chars% "Scan.Theory_Field = 3", fun s => s.theory == 3⟩)
    ⟨driver_chars% "Scan.Function_Tag", Scope.functionTag⟩
  let inside : Expr Scope Bool := both (both (both ⟨driver_chars% "Scan.Function_Field = 9", fun s => s.fn == 9⟩
    ⟨driver_chars% "Scan.Identifier_Tag", Scope.identifierTag⟩) ⟨driver_chars% "Scan.Name_Tag", Scope.nameTag⟩)
    ⟨driver_chars% "Scan.Def", Scope.definition⟩
  ⟨top.text ++ nl 14 ++ driver_chars% "and then " ++ inside.text, (both top inside).run⟩

theorem body_eq (s : Scope) : bodyTest.run s = s.inBody := by
  simp only [bodyTest, both, Scope.inBody, Bool.and_assoc]

def beginLabels : Step Scan :=
  thenDo
    (assign (driver_chars% "Scan.Labels_Depth") (fun s n => {s with labelsDepth := n})
      ⟨driver_chars% "Scan.Depth", fun s => s.frame.scope.depth⟩) 15
    (thenDo ⟨driver_chars% "Scan.Label_Goals := 0;", fun s => {s with labels.tally.goals := 0}⟩ 15
      (thenDo (assign (driver_chars% "Scan.Has_Annotation") (fun s v => {s with labels.seen := v}) (truth false)) 15
        (assign (driver_chars% "Scan.Invalid_Goal") (fun s v => {s with labels.tally.invalid := v}) (truth false))))

def advanceHeader : Step Scan :=
  let atEnd : Expr Scan Bool :=
    ⟨driver_chars% "Scan.Matched = Pattern'Last - 1", fun s => s.matched == pattern.length - 1⟩
  let commit : Step Scan :=
    ⟨driver_chars% "if " ++ bodyTest.text ++ driver_chars% "\n            then\n               " ++
      beginLabels.text ++ driver_chars% "\n            end if;",
      fun s => if bodyTest.run s.frame.scope then beginLabels.run s else s⟩
  branch 9 atEnd
    (thenDo commit 12 ⟨driver_chars% "Scan.Matched := 0;", fun s => {s with matched := 0}⟩)
    ⟨driver_chars% "Scan.Matched := Scan.Matched + 1;", fun s => {s with matched := s.matched + 1}⟩

def headerProgram : Expr (Scan × Signal × Mark) Scan :=
  let restart : Expr Signal Nat :=
    ⟨driver_chars% "elsif M = Left_Array then\n         Scan.Matched := 1;\n      else\n         Scan.Matched := 0;",
      fun t => if t.mark == .leftArray then 1 else 0⟩
  ⟨headerTest.text ++ driver_chars% "\n      if Fits then\n         " ++ advanceHeader.text ++
    nl 6 ++ restart.text ++ driver_chars% "\n      end if;",
   fun (s,t,m) =>
     let step := headerTest.run (t,m,s.site)
     if step.2 then advanceHeader.run {s with site := step.1}
     else {s with matched := restart.run t}⟩

private theorem atFile : ∀ i : Fin 28, pattern[i.val]? = some .mainFile → i.val = 15 := by decide
private theorem atLine : ∀ i : Fin 28, pattern[i.val]? = some .lineNumber → i.val = 17 := by decide

theorem header_next (s : Cursor) (c : Count) (p : Site) (small : s.matched + 1 < pattern.length) :
    advanceHeader.run (Scan.of s c p) = Scan.of {s with matched := s.matched + 1} c p := by
  have ne : s.matched ≠ pattern.length - 1 := by omega
  simp only [advanceHeader, branch, Scan.of, beq_iff_eq, ne, ↓reduceIte]

theorem header_last (o : Owner) (s : Cursor) (c : Count) (p : Site) (last : s.matched + 1 = pattern.length)
    (yes : s.scope.inBody = true) :
    advanceHeader.run (Scan.of s c p) = Scan.of {s with matched := 0, labelsDepth := s.scope.depth}
      (count o c (.beginLabels ⟨s.file,s.line⟩)) p := by
  have eq : s.matched = pattern.length - 1 := by omega
  simp only [advanceHeader, branch, Scan.of, thenDo, Frame.of, body_eq, yes, eq, beq_self_eq_true, ↓reduceIte]
  rfl

theorem header_outside (s : Cursor) (c : Count) (p : Site) (last : s.matched + 1 = pattern.length)
    (no : s.scope.inBody = false) :
    advanceHeader.run (Scan.of s c p) = Scan.of {s with matched := 0} c p := by
  have eq : s.matched = pattern.length - 1 := by omega
  simp only [advanceHeader, branch, Scan.of, thenDo, Frame.of, body_eq, no, eq, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte]

theorem normal_header (t : Token) (p : Site) (m : Mark)
    (file : m = .mainFile → ∀ w, t ≠ .quoted w)
    (line : m = .lineNumber → ∀ w, t ≠ .number w) :
    headerTest.run (signal t,m,p) = (p,t.mark == m) := by
  have f : ¬(m = .mainFile ∧ (signal t).quoted = true) := by
    rintro ⟨eq,h⟩
    cases t with
    | quoted w => exact file eq w rfl
    | number | punctuation => contradiction
  have l : ¬(m = .lineNumber ∧ (signal t).mark = .nodeNumber) := by
    rintro ⟨eq,h⟩
    change t.mark = .nodeNumber at h
    cases t with
    | number w => exact line eq w rfl
    | quoted | punctuation =>
      simp only [Token.mark] at h
      repeat' split at h
      all_goals contradiction
  simp only [headerTest, fitsMark, both, Bool.and_eq_true, beq_iff_eq, f, l, ↓reduceIte]
  rfl

theorem header_eq (o : Owner) (s : Cursor) (c : Count) (p : Site) (t : Token) (next : Cursor)
    (ns : List Notice) (ok : Current s c p) (noneActive : s.labelsDepth = 0)
    (role : Header s t next ns) :
    ∃ p', Current next (ns.foldl (count o) c) p' ∧
      headerProgram.run (Scan.of s c p,signal t,expectedMark.run (Scan.of s c p)) =
        Scan.of next (ns.foldl (count o) c) p' := by
  change ∃ p', _ ∧ headerProgram.run (Scan.of s c p,signal t,pattern[s.matched]?.getD .other) = _
  cases role with
  | file w pos eq small =>
    subst t
    have idx : s.matched = 15 := atFile ⟨s.matched, Nat.lt_of_succ_lt small⟩ pos
    let site := {p with main := (Token.quoted w).mark == Mark.mainFile}
    refine ⟨site, ?_, ?_⟩
    · constructor
      · exact fun _ => quoted_main w
      · change 18 ≤ s.matched + 1 → _
        omega
      · change s.labelsDepth ≠ 0 → _
        exact fun h => (h noneActive).elim
    · rw [pos]; exact header_next s c site small
  | line w pos eq small =>
    subst t
    have idx : s.matched = 17 := atLine ⟨s.matched, Nat.lt_of_succ_lt small⟩ pos
    let site := lineAction.run (p,w)
    refine ⟨site, ?_, ?_⟩
    · constructor
      · change s.matched + 1 = 16 ∨ s.matched + 1 = 17 → _
        omega
      · exact fun _ => line_agrees p s.file w (ok.file (Or.inr idx))
      · change s.labelsDepth ≠ 0 → _
        exact fun h => (h noneActive).elim
    · rw [pos]; exact header_next s c site small
  | literal m pos f l same small =>
    have noFile : s.matched ≠ 15 := by
      intro eq
      rw [eq] at pos
      exact f (Option.some.inj pos.symm)
    have noLine : s.matched ≠ 17 := by
      intro eq
      rw [eq] at pos
      exact l (Option.some.inj pos.symm)
    refine ⟨p, ?_, ?_⟩
    · constructor
      · change s.matched + 1 = 16 ∨ s.matched + 1 = 17 → _
        exact fun h => ok.file (by omega)
      · change 18 ≤ s.matched + 1 → _
        exact fun h => ok.complete (by omega)
      · exact ok.active
    · have normal := normal_header t p m (fun e => (f e).elim) (fun e => (l e).elim)
      change headerTest.run (signal t,m,(Scan.of s c p).site) = _ at normal
      simp only [headerProgram, pos, Option.getD_some, normal, same, beq_self_eq_true, ↓reduceIte]
      exact header_next s c p small
  | labels pos mark last active =>
    refine ⟨p, ?_, ?_⟩
    · constructor
      · exact fun h => by cases h <;> contradiction
      · exact fun h => by contradiction
      · intro _
        apply ok.complete
        change s.matched + 1 = 28 at last
        omega
    · have normal := normal_header t p .leftArray (by simp) (by simp)
      change headerTest.run (signal t,.leftArray,(Scan.of s c p).site) = _ at normal
      simp only [headerProgram, pos, Option.getD_some, normal, mark, beq_self_eq_true, ↓reduceIte]
      exact header_last o s c p last active
  | outside pos mark last active =>
    refine ⟨p, reset_current s c p noneActive 0 (by decide), ?_⟩
    have normal := normal_header t p .leftArray (by simp) (by simp)
    change headerTest.run (signal t,.leftArray,(Scan.of s c p).site) = _ at normal
    simp only [headerProgram, pos, Option.getD_some, normal, mark, beq_self_eq_true, ↓reduceIte]
    exact header_outside s c p last active
  | unrelated m pos diff f l =>
    refine ⟨p, reset_current s c p noneActive _ (by split <;> decide), ?_⟩
    have normal := normal_header t p m f l
    change headerTest.run (signal t,m,(Scan.of s c p).site) = _ at normal
    simp only [headerProgram, pos, Option.getD_some, normal, beq_iff_eq, diff, ↓reduceIte]
    rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
