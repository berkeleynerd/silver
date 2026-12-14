module

public import Silver.ProtectedWhyNativeEvent

@[expose] public section
noncomputable section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
def Mark.name : Mark → List Char
  | .leftArray => driver_chars% "Left_Array"
  | .rightArray => driver_chars% "Right_Array"
  | .leftObject => driver_chars% "Left_Object"
  | .rightObject => driver_chars% "Right_Object"
  | .comma => driver_chars% "Comma"
  | .nodeNumber => driver_chars% "Node_Number"
  | .assertTag => driver_chars% "Assert_Tag"
  | .locationTag => driver_chars% "Location_Tag"
  | .mainFile => driver_chars% "Main_File"
  | .lineNumber => driver_chars% "Line_Number"
  | .labelTag => driver_chars% "Label_Tag"
  | .annotation => driver_chars% "Annotation"
  | .other => driver_chars% "Other"

def patternSource : List Char :=
  let names := pattern.map Mark.name
  List.intercalate (driver_chars% ",\n      ")
    ([names.take 7, (names.drop 7).take 7, (names.drop 14).take 6, names.drop 20].map
      (List.intercalate (driver_chars% ", ")))

namespace Native
open Code ImageModel.JSON

set_option maxRecDepth 6000

/-- Concrete lexer bits and token alongside the fields updated by Event. -/
structure Machine where
  scan : Scan := {}
  quoted : Bool := false
  escaped : Bool := false
  digits : Bool := false
  token : Word := {}

def Machine.of (lex : Lexer) (s : Scan) (unused : Word) : Machine :=
  match lex with
  | .between => {scan := s, token := unused}
  | .quoted w esc => {scan := s, quoted := true, escaped := esc, token := w}
  | .digits w => {scan := s, digits := true, token := w}

def Machine.emit (s : Machine) (o : Owner) (m : Mark) : Machine :=
  {s with scan := eventProgram.run (o,s.scan,⟨m,s.quoted,s.token⟩)}

def tagCases : List (Tag × Mark) :=
  [(.assertion,.assertTag), (.location,.locationTag), (.main,.mainFile), (.label,.labelTag), (.annotation,.annotation)]

def tagSelection : List (Tag × Mark) → Expr Word Mark
  | [] => ⟨driver_chars% "else Other", fun _ => .other⟩
  | (tag,m) :: rest =>
    let next := tagSelection rest
    let test : Expr Word Bool :=
      ⟨driver_chars% "Matches (Scan.Token, " ++ literal tag ++ [')'], fun w => matchesText w (ascii tag.text)⟩
    ⟨driver_chars% "elsif " ++ test.text ++ driver_chars% " then " ++ m.name ++ nl 17 ++ next.text,
      fun w => if test.run w then m else next.run w⟩

/-- The initial selection uses "if" in place of the following "elsif". -/
def tagProgram : Expr Word Mark :=
  let select := tagSelection tagCases
  ⟨driver_chars% "declare Tag : constant Mark :=\n                (if " ++ select.text.drop 6 ++
     driver_chars% ");\n            begin Event (Scan, Tag, Source, Info); end;", select.run⟩

theorem tag_eq (w : Word) : tagProgram.run w = (Token.quoted w).mark := rfl

def appendToken : Expr (Machine × Nat) Machine :=
  ⟨driver_chars% "Append (Scan.Token, C);", fun (s,c) => {s with token := append s.token c}⟩

def quotedProgram : Expr (Owner × Machine × Nat) Machine :=
  let plain : Step Machine := assign (driver_chars% "Scan.Escaped") (fun s v => {s with escaped := v}) (truth false)
  let escape := beside
    (assign (driver_chars% "Scan.Escaped") (fun s : Machine => fun v => {s with escaped := v}) (truth true))
    (assign (driver_chars% "Scan.Token.Long") (fun s v => {s with token.long := v}) (truth true))
  let clear : Step Machine := assign (driver_chars% "Scan.Quoted") (fun s v => {s with quoted := v}) (truth false)
  ⟨driver_chars% "if Scan.Escaped then " ++ plain.text ++
    driver_chars% "\n         elsif C = '\\' then " ++ escape.text ++
    driver_chars% "\n         elsif C = '\"' then\n            " ++ tagProgram.text ++ nl 12 ++ clear.text ++
    driver_chars% "\n         else " ++ appendToken.text ++ driver_chars% "\n         end if;\n         return;",
   fun (o,s,c) =>
    if s.escaped then plain.run s
    else if c = 92 then escape.run s
    else if c = 34 then clear.run (s.emit o (tagProgram.run s.token))
    else appendToken.run (s,c)⟩

def resetToken : Step Machine :=
  ⟨driver_chars% "Reset (Scan.Token);", fun s => {s with token := reset s.token}⟩

def digitProgram : Expr (Machine × Nat) Machine :=
  let start := beside resetToken
    (assign (driver_chars% "Scan.Digits_Pending") (fun s v => {s with digits := v}) (truth true))
  ⟨driver_chars% "if not Scan.Digits_Pending then " ++ start.text ++ driver_chars% " end if;\n         " ++
    appendToken.text ++ driver_chars% "\n         return;",
   fun (s,c) => appendToken.run (if !s.digits then start.run s else s,c)⟩

def finishDigits : Expr (Owner × Machine) Machine :=
  let clear : Step Machine := assign (driver_chars% "Scan.Digits_Pending") (fun s v => {s with digits := v}) (truth false)
  ⟨driver_chars% "Event (Scan, " ++ Mark.nodeNumber.name ++ driver_chars% ", Source, Info);\n         " ++ clear.text,
    fun (o,s) => clear.run (s.emit o .nodeNumber)⟩

def punctuation : List (Nat × Mark) :=
  [(123,.leftObject), (125,.rightObject), (91,.leftArray), (93,.rightArray), (44,.comma)]

def punctuationCases : List (Nat × Mark) → Expr Nat (Option Mark)
  | [] =>
    let whitespace : Expr Nat Bool :=
      ⟨driver_chars% "' ' | ASCII.LF | ASCII.CR | ASCII.HT", fun c => c == 32 || c == 10 || c == 13 || c == 9⟩
    ⟨driver_chars% "when " ++ whitespace.text ++ driver_chars% " => null;\n         when others => Event (Scan, " ++
      Mark.other.name ++ driver_chars% ", Source, Info);", fun c => if whitespace.run c then none else some .other⟩
  | (c,m) :: rest =>
    let next := punctuationCases rest
    ⟨driver_chars% "when '" ++ [Char.ofNat c] ++ driver_chars% "' => Event (Scan, " ++ m.name ++
      driver_chars% ", Source, Info);" ++ nl 9 ++ next.text,
     fun x => if x = c then some m else next.run x⟩

def delimiterProgram : Expr (Owner × Machine × Nat) Machine :=
  let beginQuote := beside resetToken
    (assign (driver_chars% "Scan.Quoted") (fun s v => {s with quoted := v}) (truth true))
  let cases := punctuationCases punctuation
  ⟨driver_chars% "case C is\n         when '\"' => " ++ beginQuote.text ++ nl 9 ++ cases.text ++
    driver_chars% "\n      end case;",
   fun (o,s,c) => if c = 34 then beginQuote.run s else
     match cases.run c with
     | some mark => s.emit o mark
     | none => s⟩

def byteProgram : Expr (Owner × Machine × Nat) Machine :=
  let digitTest : Expr Nat Bool := ⟨driver_chars% "C in '0' .. '9'", fun c => decide (48 ≤ c ∧ c ≤ 57)⟩
  ⟨driver_chars% "if Scan.Quoted then\n         " ++ quotedProgram.text ++
    driver_chars% "\n      end if;\n      if " ++ digitTest.text ++ driver_chars% " then\n         " ++ digitProgram.text ++
    driver_chars% "\n      elsif Scan.Digits_Pending then\n         " ++ finishDigits.text ++
    driver_chars% "\n      end if;\n      " ++ delimiterProgram.text,
   fun (o,s,c) => if s.quoted then quotedProgram.run (o,s,c)
     else if digitTest.run c then digitProgram.run (s,c)
     else delimiterProgram.run (o,if s.digits then finishDigits.run (o,s) else s,c)⟩

def byte (o : Owner) (s : Machine) (c : Nat) := byteProgram.run (o,s,c)

def byteSource : List Char :=
  driver_chars% r###"   procedure Model_Byte (Scan : in out Model_Scan; C : Character; Source : String; Info : Packages.Metadata)
     with Global => null,
       Post => (Static =>
         Scan.Quoted = (if Scan.Quoted'Old then Scan.Escaped'Old or else C /= '"' else C = '"')
         and then Scan.Escaped =
           (if Scan.Quoted'Old then not Scan.Escaped'Old and then C = '\' else Scan.Escaped'Old)
         and then Scan.Digits_Pending =
           (if Scan.Quoted'Old then Scan.Digits_Pending'Old else C in '0' .. '9'))
   is
   begin
      "### ++ byteProgram.text ++ driver_chars% "\n   end Model_Byte;\n\n"

private theorem punctuation_eq (c : Nat) :
    (punctuationCases punctuation).run c = if gap c then none else some (Token.punctuation c).mark := by
  by_cases a : c = 123
  · subst c; rfl
  by_cases b : c = 125
  · subst c; rfl
  by_cases d : c = 91
  · subst c; rfl
  by_cases e : c = 93
  · subst c; rfl
  by_cases f : c = 44
  · subst c; rfl
  have blanks : (c == 32 || c == 10 || c == 13 || c == 9) = gap c := by
    simp only [gap, Bool.or_assoc]
    rw [Bool.or_left_comm (c == 10), Bool.or_comm (c == 13)]
    simp [Bool.or_assoc, Bool.or_comm]
  have unknown : (Token.punctuation c).mark = .other := by
    simp only [Token.mark]
    split <;> grind
  simp only [punctuationCases, punctuation, a, b, d, e, f, ↓reduceIte, blanks, unknown]

private theorem noNode (c : Nat) : (Token.punctuation c).mark ≠ .nodeNumber := by
  simp only [Token.mark]
  split <;> first | contradiction | decide

private theorem delimiter_eq (o : Owner) (s : Scan) (w : Word) (c : Nat) :
    delimiterProgram.run (o,Machine.of .between s w,c) =
      Machine.of (delimiter c).1 ((delimiter c).2.foldl (event o) s) w := by
  by_cases quote : c = 34
  · subst c; rfl
  simp only [delimiterProgram, quote, ↓reduceIte, punctuation_eq, delimiter]
  cases gap c with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Machine.emit, Machine.of, delimiter_ignores o s _ w (noNode c)]
    rfl

theorem byte_eq (o : Owner) (lex : Lexer) (s : Scan) (w : Word) (c : Nat) :
    let step := consume (event o) (lex,s) c
    byte o (Machine.of lex s w) c =
      Machine.of step.1 step.2 (Machine.of lex s w).token := by
  have dig : decide (48 ≤ c ∧ c ≤ 57) = digit c := rfl
  cases lex with
  | between =>
    simp only [consume, lexByte, byte, byteProgram, dig, Machine.of, Bool.false_eq_true, ↓reduceIte]
    cases digit c with
    | false => exact delimiter_eq o s w c
    | true =>
      simp only [digitProgram, appendToken, beside, assign, resetToken, truth, reset_eq, append_eq]
      rfl
  | digits pending =>
    simp only [consume, lexByte, byte, byteProgram, dig, Machine.of, Bool.false_eq_true, ↓reduceIte]
    cases digit c with
    | false => exact delimiter_eq o (event o s (.number pending)) pending c
    | true =>
      simp only [digitProgram, appendToken, append_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
  | quoted pending esc =>
    cases esc with
    | true => rfl
    | false =>
      simp only [consume, lexByte, byte, byteProgram, Machine.of, quotedProgram, Bool.false_eq_true, ↓reduceIte]
      by_cases slash : c = 92
      · subst c; rfl
      by_cases quote : c = 34
      · subst c; rfl
      simp only [slash, quote, ↓reduceIte, appendToken, append_eq]
      rfl

theorem bytes_eq (o : Owner) (lex : Lexer) (s : Scan) (w : Word) (cs : List Nat) :
    ∃ stale, cs.foldl (byte o) (Machine.of lex s w) =
      Machine.of (tokenize lex cs).1 ((tokenize lex cs).2.foldl (event o) s) stale := by
  induction cs generalizing lex s w with
  | nil => exact ⟨w,rfl⟩
  | cons c cs ih =>
    rw [List.foldl_cons, byte_eq]
    simp only [consume, tokenize, List.foldl_append]
    exact ih _ _ _

end Native
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
