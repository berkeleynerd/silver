module

public import Silver.ProtectedWhyNativeLabel
public import Silver.ProtectedWhyOrder

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
open Code ImageModel.JSON

set_option maxRecDepth 4000

/-- The part of Model_Scan updated by Scope_Event. The theory being
counted is selected only at its closing delimiter. -/
structure Frame where
  scope : Scope := {}
  theory : Tally := {}
  result : Result := {}

def Frame.of (s : Scope) (c : Count) : Frame := ⟨s,c.theory,c.result⟩

def Bounded (s : Scope) : Prop :=
  s.theory ≤ 10 ∧ s.fn ≤ 10 ∧ s.ident ≤ 10 ∧ s.name ≤ 10

def Code.guardDo {σ : Type} (indent : Nat) (test : Expr σ Bool) (body : Step σ) : Step σ :=
  ⟨driver_chars% "if " ++ test.text ++ driver_chars% " then" ++ nl (indent + 3) ++ body.text ++
    nl indent ++ driver_chars% "end if;", fun s => if test.run s then body.run s else s⟩

def Code.depthCase {σ : Type} (depth : σ → Nat) (wide : Bool × Bool × Bool × Bool)
    (three five six seven : Step σ) : Step σ :=
  let gap := fun (multi : Bool) => if multi then nl 15 else [' ']
  ⟨driver_chars% "case Scan.Depth is\n            when 3 =>" ++ gap wide.1 ++ three.text ++
    driver_chars% "\n            when 5 =>" ++ gap wide.2.1 ++ five.text ++
    driver_chars% "\n            when 6 =>" ++ gap wide.2.2.1 ++ six.text ++
    driver_chars% "\n            when 7 =>" ++ gap wide.2.2.2 ++ seven.text ++
    driver_chars% "\n            when others => null;\n         end case;",
    fun s => match depth s with
      | 3 => three.run s
      | 5 => five.run s
      | 6 => six.run s
      | 7 => seven.run s
      | _ => s⟩

def Code.scopeAction (action : Step Scope) : Step Frame :=
  ⟨action.text, fun s => {s with scope := action.run s.scope}⟩

def advance : Step Nat :=
  let room : Expr Nat Bool := ⟨driver_chars% "N < Field_Number'Last", fun n => decide (n < 10)⟩
  let inc : Step Nat := ⟨driver_chars% "N := N + 1;", fun n => n + 1⟩
  ⟨driver_chars% "if " ++ room.text ++ driver_chars% " then " ++ inc.text ++ driver_chars% " end if;",
    fun n => if room.run n then inc.run n else n⟩

theorem advance_eq {n : Nat} (small : n ≤ 10) : advance.run n = min 10 (n + 1) := by
  change (if decide (n < 10) then n + 1 else n) = _
  simp only [decide_eq_true_eq]
  split <;> omega

def commaProgram : Step Scope :=
  depthCase Scope.depth (false,false,false,false)
    ⟨driver_chars% "Advance (Scan.Theory_Field);", fun s => {s with theory := advance.run s.theory}⟩
    ⟨driver_chars% "Advance (Scan.Function_Field);", fun s => {s with fn := advance.run s.fn}⟩
    ⟨driver_chars% "Advance (Scan.Identifier_Field);", fun s => {s with ident := advance.run s.ident}⟩
    ⟨driver_chars% "Advance (Scan.Name_Field);", fun s => {s with name := advance.run s.name}⟩

theorem comma_eq (s : Scope) (b : Bounded s) :
    commaProgram.run s = s.next ∧ Bounded s.next := by
  simp only [commaProgram, depthCase, advance_eq b.1, advance_eq b.2.1, advance_eq b.2.2.1,
    advance_eq b.2.2.2, Scope.next]
  constructor
  · generalize s.depth = d
    rcases d with _ | _ | _ | _ | _ | _ | _ | _ | d <;> rfl
  · split <;> simp only [Bounded] at * <;> omega

def matchesTag (w : Word) (tag : Tag) : Expr Scope Bool :=
  ⟨driver_chars% "Matches (Scan.Token, " ++ literal tag ++ [')'],
    fun _ => matchesText w (ascii tag.text)⟩

def theoryProgram (w : Word) : Step Scope :=
  let tag := assign (driver_chars% "Scan.Theory_Tag") (fun s v => {s with theoryTag := v}) (matchesTag w .theory)
  let owner : Expr Scope Bool :=
    ⟨driver_chars% "not Scan.Token.Long and then\n                    Metadata.Folded (Scan.Token.Data (1 .. Scan.Token.Last)) = " ++
       literal .owner, fun _ => !w.long && folded w.data == ascii (Tag.text .owner)⟩
  let main := assign (driver_chars% "Scan.Main_Theory") (fun s v => {s with mainTheory := v}) owner
  ⟨driver_chars% "if Scan.Theory_Field = 0 then " ++ tag.text ++
    driver_chars% "\n               elsif Scan.Theory_Field = 4 then\n                  " ++
    main.text ++ driver_chars% "\n               end if;",
   fun s => if s.theory = 0 then tag.run s else if s.theory = 4 then main.run s else s⟩

def nameProgram (w : Word) : Step Scope :=
  let tag := assign (driver_chars% "Scan.Name_Tag") (fun s v => {s with nameTag := v}) (matchesTag w .name)
  let defn := assign (driver_chars% "Scan.Def") (fun s v => {s with definition := v}) (matchesTag w .definition)
  ⟨driver_chars% "if Scan.Name_Field = 0 then " ++ tag.text ++
    driver_chars% "\n                  elsif Scan.Name_Field = 3 then " ++
    defn.text ++ driver_chars% "\n                  end if;",
   fun s => if s.name = 0 then tag.run s else if s.name = 3 then defn.run s else s⟩

def textProgram (w : Word) : Step Scope :=
  depthCase Scope.depth (true,true,true,true)
    (theoryProgram w)
    (guardDo 15 (both ⟨driver_chars% "Scan.Theory_Field = 3", fun s => s.theory == 3⟩
      ⟨driver_chars% "Scan.Function_Field = 0", fun s => s.fn == 0⟩)
      (assign (driver_chars% "Scan.Function_Tag") (fun s v => {s with functionTag := v}) (matchesTag w .functionDecl)))
    (guardDo 15 (both ⟨driver_chars% "Scan.Function_Field = 3", fun s => s.fn == 3⟩
      ⟨driver_chars% "Scan.Identifier_Field = 0", fun s => s.ident == 0⟩)
      (assign (driver_chars% "Scan.Identifier_Tag") (fun s v => {s with identifierTag := v}) (matchesTag w .identifier)))
    (guardDo 15 (both ⟨driver_chars% "Scan.Function_Field = 3", fun s => s.fn == 3⟩
      ⟨driver_chars% "Scan.Identifier_Field = 3", fun s => s.ident == 3⟩) (nameProgram w))

theorem text_independent (w : Word) : (textProgram w).text = (textProgram {}).text := rfl

theorem text_eq (s : Scope) (w : Word) : (textProgram w).run s = s.see w := by
  simp only [textProgram, depthCase, theoryProgram, nameProgram, guardDo, both, assign,
    matchesTag, matchesText_eq, folded_eq, Bool.and_eq_true, beq_iff_eq, Scope.see, Word.matchesText]
  generalize s.depth = d
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | d <;> rfl

theorem bounded_text (s : Scope) (w : Word) (b : Bounded s) : Bounded (s.see w) := by
  unfold Scope.see
  repeat' split
  all_goals exact b

def beginTheory : Step Frame :=
  thenDo
    (scopeAction <| beside
      ⟨driver_chars% "Scan.Theory_Field := 0;", fun s => {s with theory := 0}⟩
      (beside (assign (driver_chars% "Scan.Theory_Tag") (fun s v => {s with theoryTag := v}) (truth false))
        (assign (driver_chars% "Scan.Main_Theory") (fun s v => {s with mainTheory := v}) (truth false)))) 15
    (beside ⟨driver_chars% "Scan.Theory_Goals := 0;", fun s => {s with theory.goals := 0}⟩
      (assign (driver_chars% "Scan.Theory_Invalid") (fun s v => {s with theory.invalid := v}) (truth false)))

def beginFunction : Step Scope :=
  thenDo
    (beside ⟨driver_chars% "Scan.Function_Field := 0;", fun s => {s with fn := 0}⟩
      (beside (assign (driver_chars% "Scan.Function_Tag") (fun s v => {s with functionTag := v}) (truth false))
        (assign (driver_chars% "Scan.Identifier_Tag") (fun s v => {s with identifierTag := v}) (truth false)))) 15
    (beside (assign (driver_chars% "Scan.Name_Tag") (fun s v => {s with nameTag := v}) (truth false))
      (assign (driver_chars% "Scan.Def") (fun s v => {s with definition := v}) (truth false)))

def openProgram : Step Frame :=
  let full : Expr Frame Bool := ⟨driver_chars% "Scan.Depth = Silver_Image_Model.Byte_Count'Last",
    fun s => s.scope.depth == 9223372036854775807⟩
  let enter := thenDo (scopeAction ⟨driver_chars% "Scan.Depth := Scan.Depth + 1;",
    fun s => {s with depth := s.depth + 1}⟩) 9
    (depthCase (fun s => s.scope.depth) (true,true,false,false) beginTheory (scopeAction beginFunction)
      (scopeAction ⟨driver_chars% "Scan.Identifier_Field := 0;", fun s => {s with ident := 0}⟩)
      (scopeAction ⟨driver_chars% "Scan.Name_Field := 0;", fun s => {s with name := 0}⟩))
  ⟨driver_chars% "if " ++ full.text ++ driver_chars% " then Scan.Failed := True; return; end if;\n         " ++ enter.text,
   fun s => if full.run s then {s with result.failed := true} else enter.run s⟩

theorem open_eq (o : Owner) (s : Scope) (c : Count) (room : s.depth < 9223372036854775807) :
    openProgram.run (Frame.of s c) =
      Frame.of s.enter ((if s.depth = 2 then [Notice.beginTheory] else []).foldl (count o) c) := by
  simp only [openProgram, thenDo, scopeAction, depthCase, Frame.of, beq_iff_eq,
    Nat.ne_of_lt room, ↓reduceIte, Scope.enter]
  generalize s.depth = d
  rcases d with _ | _ | _ | _ | _ | _ | _ | d <;> rfl

theorem bounded_open (s : Scope) (b : Bounded s) : Bounded s.enter := by
  simp only [Scope.enter]
  split <;> simp only [Bounded] at * <;> omega

def commitProgram : Step Frame :=
  let invalid := assign (σ := Frame) (driver_chars% "Scan.Failed") (fun s v => {s with result.failed := v})
    (either ⟨driver_chars% "Scan.Failed", fun s => s.result.failed⟩
      ⟨driver_chars% "Scan.Theory_Invalid", fun s => s.theory.invalid⟩)
  let duplicate := assign (σ := Frame) (driver_chars% "Scan.Failed") (fun s v => {s with result.failed := v})
    (either (either ⟨driver_chars% "Scan.Failed", fun s => s.result.failed⟩
      ⟨driver_chars% "Scan.Found", fun s => s.result.found⟩)
      ⟨driver_chars% "Scan.Theory_Goals > 1", fun s => decide (s.theory.goals > 1)⟩)
  thenDo invalid 12
    (guardDo 12 ⟨driver_chars% "Scan.Theory_Goals /= 0", fun s => s.theory.goals != 0⟩
      (thenDo duplicate 15 (assign (driver_chars% "Scan.Found") (fun s v => {s with result.found := v}) (truth true))))

theorem commit_eq (s : Frame) :
    commitProgram.run s = {s with result := s.result.commit s.theory} := by
  simp only [commitProgram, thenDo, assign, either, guardDo, truth, Result.commit, bne_iff_ne]
  by_cases empty : s.theory.goals = 0 <;> simp only [empty, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]

def closeProgram : Step Frame :=
  let leave := thenDo
    (guardDo 9 (both (both ⟨driver_chars% "Scan.Depth = 3", fun s : Frame => s.scope.depth == 3⟩
      ⟨driver_chars% "Scan.Theory_Tag", fun s => s.scope.theoryTag⟩)
      ⟨driver_chars% "Scan.Main_Theory", fun s => s.scope.mainTheory⟩) commitProgram) 9
    (scopeAction ⟨driver_chars% "Scan.Depth := Scan.Depth - 1;", fun s => {s with depth := s.depth - 1}⟩)
  ⟨driver_chars% "if Scan.Depth = 0 then Scan.Failed := True; return; end if;\n         " ++ leave.text,
   fun s => if s.scope.depth = 0 then {s with result.failed := true} else leave.run s⟩

theorem close_eq (o : Owner) (s : Scope) (c : Count) (positive : 0 < s.depth) :
    closeProgram.run (Frame.of s c) =
      Frame.of {s with depth := s.depth - 1}
        ((if s.depth = 3 then [Notice.endTheory (s.theoryTag && s.mainTheory)] else []).foldl (count o) c) := by
  simp only [closeProgram, thenDo, guardDo, both, scopeAction, commit_eq, Frame.of, Nat.ne_of_gt positive,
    ↓reduceIte, Bool.and_assoc]
  by_cases closing : s.depth = 3
  · simp only [show (s.depth == 3) = true from beq_iff_eq.mpr closing, Bool.true_and,
      ite_eq_left closing, List.foldl_cons, List.foldl_nil, count]
    cases (s.theoryTag && s.mainTheory) <;> rfl
  · simp only [beq_iff_eq, Bool.and_eq_true, closing, false_and, ↓reduceIte, List.foldl_nil]

/-- The event arguments M, Scan.Quoted, Scan.Token. Punctuation does not
read the buffer. On entry the lexer can still hold its previous bytes. -/
structure Signal where
  mark : Mark
  quoted : Bool
  token : Word

def signal (t : Token) : Signal :=
  ⟨t.mark, t matches .quoted _, match t with
    | .number w | .quoted w => w
    | .punctuation _ => {}⟩

def scopeProgram : Expr (Frame × Signal) Frame :=
  let opening : Expr Signal Bool :=
    ⟨driver_chars% "M in Left_Array | Left_Object", fun t => t.mark == .leftArray || t.mark == .leftObject⟩
  let closing : Expr Signal Bool :=
    ⟨driver_chars% "M in Right_Array | Right_Object", fun t => t.mark == .rightArray || t.mark == .rightObject⟩
  let comma : Expr Signal Bool := ⟨driver_chars% "M = Comma", fun t => t.mark == .comma⟩
  ⟨driver_chars% "if " ++ opening.text ++ driver_chars% " then\n         " ++ openProgram.text ++
    driver_chars% "\n      elsif " ++ closing.text ++ driver_chars% " then\n         " ++ closeProgram.text ++
    driver_chars% "\n      elsif " ++ comma.text ++ driver_chars% " then\n         " ++ commaProgram.text ++
    driver_chars% "\n      elsif Scan.Quoted then\n         " ++ (textProgram {}).text ++
    driver_chars% "\n      end if;",
   fun (s,t) => if opening.run t then openProgram.run s
     else if closing.run t then closeProgram.run s
     else if comma.run t then (scopeAction commaProgram).run s
     else if t.quoted then (scopeAction (textProgram t.token)).run s else s⟩

theorem scope_eq (o : Owner) (s : Scope) (t : Token) (c : Count) (next : Scope) (ns : List Notice)
    (bound : Bounded s) (frame : Address s t next ns) :
    scopeProgram.run (Frame.of s c, signal t) = Frame.of next (ns.foldl (count o) c) ∧ Bounded next := by
  simp only [scopeProgram, scopeAction, text_eq]
  have current := (comma_eq s bound).1
  change commaProgram.run (Frame.of s c).scope = _ at current
  rw [current]
  change (if t.mark == .leftArray || t.mark == .leftObject then openProgram.run (Frame.of s c)
    else if t.mark == .rightArray || t.mark == .rightObject then closeProgram.run (Frame.of s c)
    else if t.mark == .comma then {Frame.of s c with scope := s.next}
    else if (signal t).quoted then {Frame.of s c with scope := s.see (signal t).token}
    else Frame.of s c) = _ ∧ _
  cases frame with
  | openNode kind room =>
    rcases kind with eq | eq <;> rw [eq] <;> exact ⟨open_eq o s c room, bounded_open s bound⟩
  | closeNode kind positive =>
    rcases kind with eq | eq <;> rw [eq] <;> exact ⟨close_eq o s c positive, bound⟩
  | separator kind =>
    rw [kind]
    exact ⟨rfl, (comma_eq s bound).2⟩
  | number w eq => subst t; exact ⟨rfl, bound⟩
  | text w eq =>
    subst t
    have kind : (Token.quoted w).mark != .leftArray ∧ (Token.quoted w).mark != .leftObject ∧
        (Token.quoted w).mark != .rightArray ∧ (Token.quoted w).mark != .rightObject ∧
        (Token.quoted w).mark != .comma := by
      generalize h : (Token.quoted w).mark = m
      simp only [Token.mark] at h
      repeat' split at h
      all_goals subst m; decide
    simp only [bne_iff_ne] at kind
    simp only [Bool.or_eq_true, beq_iff_eq, kind.1, kind.2.1, kind.2.2.1, kind.2.2.2.1, kind.2.2.2.2,
      false_or, ↓reduceIte]
    exact ⟨rfl, bounded_text s w bound⟩
  | other x eq kind => subst t; rw [kind]; exact ⟨rfl, bound⟩

def scopeSource : List Char :=
  driver_chars% r###"   procedure Scope_Event (Scan : in out Model_Scan; M : Mark)
     with Global => null,
       Post => (Static => Scan.Quoted = Scan.Quoted'Old
         and then Scan.Escaped = Scan.Escaped'Old
         and then Scan.Digits_Pending = Scan.Digits_Pending'Old
         and then Scan.Token = Scan.Token'Old)
   is
      use type Silver_Image_Model.Byte_Count;
      procedure Advance (N : in out Field_Number) with Global => null is
      begin
         "### ++ advance.text ++ driver_chars% "\n      end Advance;\n   begin\n      " ++
  scopeProgram.text ++ driver_chars% "\n   end Scope_Event;\n\n"

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why.Native
