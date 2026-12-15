module

public import Silver.ProtectedWhyNativeHeader

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
open Code

set_option maxRecDepth 5000

def registerProgram : Expr (Owner × Signal × Site × Labels) Labels :=
  let call : Expr (Owner × Site × Word) (Option Bool) :=
    ⟨driver_chars% "Located := Ceiling_Goal (Scan.Token, Source, Info, Scan.Loc_Line, Registered);",
      ceilingProgram.run⟩
  let failed : Expr (Bool × Site × Bool) Bool :=
    either ⟨driver_chars% "Scan.Invalid_Goal", fun (bad,_,_) => bad⟩
      (neg ⟨driver_chars% "(Scan.Main_Location and Located)", fun (_,p,v) => p.main && v⟩)
  let add : Expr Nat Nat :=
    ⟨driver_chars% "Natural'Min (2, Scan.Label_Goals + 1)", fun n => min 2 (n+1)⟩
  ⟨driver_chars% "declare\n                  Registered, Located : Boolean;\n               begin\n                  " ++
    call.text ++ driver_chars% "\n                  if Registered then\n                     Scan.Invalid_Goal := " ++
    failed.text ++ driver_chars% ";\n                     Scan.Label_Goals := " ++ add.text ++
    driver_chars% ";\n                  end if;\n               end;",
   fun (o,t,p,s) => match call.run (o,p,t.token) with
     | none => s
     | some located =>
        {s with tally := ⟨add.run s.tally.goals, failed.run (s.tally.invalid,p,located)⟩}⟩

def labelProgram : Expr (Owner × Signal × Site × Labels) Labels :=
  let annotate : Step Labels := assign (driver_chars% "Scan.Has_Annotation") (fun s v => {s with seen := v}) (truth true)
  ⟨driver_chars% "if M = Annotation then\n               " ++ annotate.text ++
    driver_chars% "\n            else\n               " ++ registerProgram.text ++ driver_chars% "\n            end if;",
   fun (o,t,p,s) => if t.mark = .annotation then annotate.run s else registerProgram.run (o,t,p,s)⟩

theorem quoted_annotation (w : Word) :
    ((Token.quoted w).mark = .annotation) ↔ w.matchesText (Tag.text .annotation) = true := by
  by_cases ann : w.matchesText (Tag.text .annotation) = true
  · simp only [Word.matchesText, Bool.and_eq_true, beq_iff_eq] at ann
    simp only [Token.mark, Word.matchesText, ann.1, ann.2]
    decide
  · simp only [Token.mark, ann, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals simp

theorem label_eq (o : Owner) (valid : o.sources.Valid) (p : Site) (loc : Location) (s : Labels) (w : Word)
    (agrees : p.Agrees loc) :
    labelProgram.run (o,signal (.quoted w),p,s) = s.takeWord o loc w := by
  simp only [labelProgram, signal, registerProgram, neg, either, assign, truth, quoted_annotation,
    Labels.takeWord, ← classify_eq o valid p loc agrees, Tally.add]
  cases ceilingProgram.run (o,p,w) <;> rfl

def endLabels : Step Scan :=
  let invalid : Step Scan :=
    assign (driver_chars% "Scan.Theory_Invalid") (fun s v => {s with frame.theory.invalid := v})
      (either ⟨driver_chars% "Scan.Theory_Invalid", fun s => s.frame.theory.invalid⟩
        ⟨driver_chars% "Scan.Invalid_Goal", fun s => s.labels.tally.invalid⟩)
  let add : Step Scan :=
    assign (driver_chars% "Scan.Theory_Goals") (fun s n => {s with frame.theory.goals := n})
      ⟨driver_chars% "Natural'Min (2, Scan.Theory_Goals + Scan.Label_Goals)",
        fun s => min 2 (s.frame.theory.goals + s.labels.tally.goals)⟩
  thenDo (guardDo 12 ⟨driver_chars% "Scan.Has_Annotation", fun s => s.labels.seen⟩ (thenDo invalid 15 add)) 12
    ⟨driver_chars% "Scan.Labels_Depth := 0;", fun s => {s with labelsDepth := 0}⟩

theorem end_eq (o : Owner) (s : Cursor) (c : Count) (p : Site) :
    endLabels.run (Scan.of s c p) = Scan.of {s with labelsDepth := 0} (count o c .endLabels) p := by
  simp only [endLabels, thenDo, guardDo, Scan.of, Frame.of, count]
  by_cases seen : c.labels.seen = true <;> simp only [seen, ↓reduceIte] <;> rfl

def labelsProgram : Expr (Owner × Signal × Scan) Scan :=
  let close : Expr (Signal × Scan) Bool :=
    both ⟨driver_chars% "M = Right_Array", fun (t,_) => t.mark == .rightArray⟩
      ⟨driver_chars% "Scan.Depth < Scan.Labels_Depth", fun (_,s) => decide (s.frame.scope.depth < s.labelsDepth)⟩
  let member : Expr (Signal × Scan) Bool :=
    both ⟨driver_chars% "Scan.Depth = Scan.Labels_Depth", fun (_,s) => s.frame.scope.depth == s.labelsDepth⟩
      ⟨driver_chars% "Scan.Quoted", fun (t,_) => t.quoted⟩
  ⟨driver_chars% "if " ++ close.text ++ driver_chars% " then\n            " ++ endLabels.text ++
    driver_chars% "\n         elsif " ++ member.text ++ driver_chars% " then\n            " ++ labelProgram.text ++
    driver_chars% "\n         end if;\n         return;",
   fun (o,t,s) => if close.run (t,s) then endLabels.run s
     else if member.run (t,s) then {s with labels := labelProgram.run (o,t,s.site,s.labels)}
     else s⟩

def placementProgram : Expr (Owner × Signal × Scan × Mark) Scan :=
  let active : Expr Scan Bool := ⟨driver_chars% "Scan.Labels_Depth /= 0", fun s => s.labelsDepth != 0⟩
  ⟨driver_chars% "if " ++ active.text ++ driver_chars% r###" then
         --  Why labels are a set. GNAT may emit the GP_Check name before
         --  or after vc:annotation. Count only members of this label list.
         "### ++ labelsProgram.text ++ nl 6 ++ headerProgram.text,
    fun (o,t,s,m) => if active.run s then labelsProgram.run (o,t,s)
      else headerProgram.run (s,t,m)⟩

theorem placement_eq (o : Owner) (valid : o.sources.Valid) (s : Cursor) (c : Count)
    (p : Site) (t : Token) (next : Cursor) (ns : List Notice)
    (ok : Current s c p) (whereAt : Placement s t next ns) :
    ∃ p', Current next (ns.foldl (count o) c) p' ∧
      placementProgram.run (o,signal t,Scan.of s c p,expectedMark.run (Scan.of s c p)) =
        Scan.of next (ns.foldl (count o) c) p' := by
  have depth : (Scan.of s c p).labelsDepth = s.labelsDepth := rfl
  have scope : (Scan.of s c p).frame.scope.depth = s.scope.depth := rfl
  simp only [placementProgram, depth, bne_iff_ne]
  cases whereAt with
  | body noneActive header =>
    simp only [noneActive, ne_eq, not_true_eq_false, ↓reduceIte]
    exact header_eq o s c p t next ns ok noneActive header
  | close active mark less =>
    refine ⟨p, ⟨ok.file, ok.complete, fun h => (h rfl).elim⟩, ?_⟩
    simp only [ite_eq_left active, ↓reduceIte, labelsProgram, both, depth, scope, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, less, show (signal t).mark = .rightArray from mark, and_self, end_eq o]
    rfl
  | member w active token same =>
    subst t
    refine ⟨p, ⟨ok.file, ok.complete, ok.active⟩, ?_⟩
    simp only [ite_eq_left active, ↓reduceIte, labelsProgram, both, depth, scope, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, same, Nat.lt_irrefl, and_false, true_and]
    change {Scan.of s c p with labels := labelProgram.run (o,signal (.quoted w),p,c.labels)} = _
    rw [label_eq o valid p c.location c.labels w (ok.active active)]
    rfl
  | nested active ge other =>
    have no : ¬(s.scope.depth = s.labelsDepth ∧ (signal t).quoted = true) := by
      rintro ⟨eq,quoted⟩
      cases t with
      | quoted w => exact other w rfl eq
      | number | punctuation => contradiction
    refine ⟨p,ok,?_⟩
    simp only [ite_eq_left active, ↓reduceIte, labelsProgram, both, depth, scope, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, Nat.not_lt_of_ge ge, and_false, no, List.foldl_nil]

def eventProgram : Expr (Owner × Scan × Signal) Scan :=
  let scopeCall : Expr (Scan × Signal) Scan :=
    ⟨driver_chars% "Scope_Event (Scan, M);", fun (s,t) => {s with frame := scopeProgram.run (s.frame,t)}⟩
  ⟨expectedMark.text ++ nl 6 ++ fitsMark.text ++ driver_chars% "\n   begin\n      " ++ scopeCall.text ++
    nl 6 ++ placementProgram.text,
   fun (o,s,t) => let expected := expectedMark.run s
                  placementProgram.run (o,t,scopeCall.run (s,t),expected)⟩

def event (o : Owner) (s : Scan) (t : Token) : Scan :=
  eventProgram.run (o,s,signal t)

private theorem address_keeps (o : Owner) (s : Scope) (t : Token) (n : Scope)
    (c : Count) (ns : List Notice) (a : Address s t n ns) :
    (ns.foldl (count o) c).location = c.location ∧ (ns.foldl (count o) c).labels = c.labels := by
  cases a with
  | openNode => split <;> exact ⟨rfl,rfl⟩
  | closeNode =>
    split
    · cases (s.theoryTag && s.mainTheory) <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem event_eq (o : Owner) (valid : o.sources.Valid) (s : Cursor) (c : Count)
    (p : Site) (t : Token) (scope : Scope) (next : Cursor) (first here : List Notice)
    (bound : Bounded s.scope) (ok : Current s c p)
    (a : Address s.scope t scope first) (place : Placement {s with scope} t next here) :
    Bounded next.scope ∧ ∃ p', Current next ((first ++ here).foldl (count o) c) p' ∧
      event o (Scan.of s c p) t = Scan.of next ((first ++ here).foldl (count o) c) p' := by
  obtain ⟨effect, nextBound⟩ := scope_eq o s.scope t c scope first bound a
  obtain ⟨loc, labels⟩ := address_keeps o _ _ _ c _ a
  have nextScope : next.scope = scope := by
    cases place with
    | body _ h => cases h <;> rfl
    | _ => rfl
  have current : Current {s with scope} (first.foldl (count o) c) p :=
    ⟨ok.file,ok.complete,by rw [loc]; exact ok.active⟩
  have changed : {Scan.of s c p with frame := scopeProgram.run ((Scan.of s c p).frame,signal t)} =
      Scan.of {s with scope} (first.foldl (count o) c) p := by
    simp only [Scan.of, effect, labels]
  rw [nextScope, List.foldl_append]
  simp only [event, eventProgram, changed]
  exact ⟨nextBound, placement_eq o valid _ _ _ _ _ _ current place⟩

private theorem bad_count (o : Owner) (c : Count) (ns : List Notice) (bad : c.result.failed = true) :
    (ns.foldl (count o) c).result.failed = true := by
  induction ns generalizing c with
  | nil => exact bad
  | cons n ns ih =>
    apply ih
    cases n <;> simp only [count, Result.commit] <;> (repeat' split) <;> simp [bad]

/-- All prefixes are covered, including inside an unfinished theory or
header. A successful final tally excludes failure at an earlier prefix. -/
theorem events_exact (o : Owner) (valid : o.sources.Valid) (s : Cursor) (c : Count)
    (p : Site) (ts : List Token) (ns : List Notice) (bound : Bounded s.scope)
    (ok : Current s c p) (layout : Layout s ts ns) :
    (ts.foldl (event o) (Scan.of s c p)).frame.result = (ns.foldl (count o) c).result ∧
    ((ns.foldl (count o) c).result.failed = false →
      ∀ before after, ts = before ++ after →
        (before.foldl (event o) (Scan.of s c p)).frame.result.failed = false) := by
  induction layout generalizing c p with
  | done =>
    refine ⟨rfl,?_⟩
    intro good pre post eq
    cases pre with
    | nil => exact good
    | cons => contradiction
  | @more s t scope first next here rest later address place _ ih =>
    obtain ⟨bounded,p',current,step⟩ := event_eq o valid s c p t scope next first here bound ok address place
    obtain ⟨exactTail,clean⟩ := ih _ _ bounded current
    constructor
    · rw [List.foldl_append, List.foldl_cons, step]
      exact exactTail
    · intro good pre post eq
      cases pre with
      | nil =>
        change c.result.failed = false
        cases h : c.result.failed with
        | false => rfl
        | true => rw [bad_count o c _ h] at good; contradiction
      | cons x xs =>
        obtain ⟨head,tail⟩ := List.cons.inj eq
        subst x
        rw [List.foldl_cons,step]
        rw [List.foldl_append] at good
        exact clean good xs post tail

/-- A delimiter cannot expose stale bytes left in Scan.Token after a
word. The quoted branch and the Node_Number case are the only readers. -/
theorem delimiter_ignores (o : Owner) (s : Scan) (m : Mark) (w : Word) (other : m ≠ .nodeNumber) :
    eventProgram.run (o,s,⟨m,false,w⟩) = eventProgram.run (o,s,⟨m,false,{}⟩) := by
  have scope : scopeProgram.run (s.frame,⟨m,false,w⟩) = scopeProgram.run (s.frame,⟨m,false,{}⟩) := by
    simp only [scopeProgram, Bool.false_eq_true, ↓reduceIte]
  simp only [eventProgram, scope]
  generalize scopeProgram.run (s.frame,⟨m,false,{}⟩) = next
  simp only [placementProgram, labelsProgram, headerProgram, headerTest, fitsMark, both,
    Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, other, and_false, ↓reduceIte]

def eventSource : List Char :=
  driver_chars% r###"   --  An event observes the completed lexer token. Only the byte reader
   --  changes the token and the quoted, escaped or digit-pending lexer state.
   procedure Event
     (Scan : in out Model_Scan; M : Mark; Source : String; Info : Packages.Metadata)
     with Global => null,
       Post => (Static => Scan.Quoted = Scan.Quoted'Old
         and then Scan.Escaped = Scan.Escaped'Old
         and then Scan.Digits_Pending = Scan.Digits_Pending'Old
         and then Scan.Token = Scan.Token'Old)
   is
      use type Silver_Image_Model.Byte_Count;
      "### ++ eventProgram.text ++ driver_chars% "\n   end Event;\n\n"

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
