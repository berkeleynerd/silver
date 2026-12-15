module

public import Silver.ProtectedWhyLabels

@[expose] public section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
open ImageModel.JSON

inductive Mark
  | leftArray | rightArray | leftObject | rightObject | comma | nodeNumber
  | assertTag | locationTag | mainFile | lineNumber | labelTag | annotation | other
  deriving Repr, Inhabited, DecidableEq

def Token.mark : Token → Mark
  | .punctuation 91 => .leftArray
  | .punctuation 93 => .rightArray
  | .punctuation 123 => .leftObject
  | .punctuation 125 => .rightObject
  | .punctuation 44 => .comma
  | .number _ => .nodeNumber
  | .quoted w =>
    if w.matchesText (Tag.text .assertion) then .assertTag
    else if w.matchesText (Tag.text .location) then .locationTag
    else if w.matchesText (Tag.text .main) then .mainFile
    else if w.matchesText (Tag.text .label) then .labelTag
    else if w.matchesText (Tag.text .annotation) then .annotation
    else .other
  | _ => .other

def pattern : List Mark :=
  [.leftArray, .assertTag, .comma, .nodeNumber, .comma, .nodeNumber, .comma,
   .leftArray, .locationTag, .comma, .nodeNumber, .comma, .nodeNumber, .comma,
   .leftArray, .mainFile, .comma, .lineNumber, .rightArray, .comma,
   .leftArray, .labelTag, .comma, .nodeNumber, .comma, .nodeNumber, .comma, .leftArray]

/-- Only these four array depths can affect owner selection. An underscore
or a quoted tag elsewhere in the document cannot designate the Main body. -/
structure Scope where
  depth : Nat := 0
  theory : Nat := 0
  fn : Nat := 0
  ident : Nat := 0
  name : Nat := 0
  theoryTag : Bool := false
  mainTheory : Bool := false
  functionTag : Bool := false
  identifierTag : Bool := false
  nameTag : Bool := false
  definition : Bool := false
  deriving Inhabited

def Scope.inBody (s : Scope) : Bool :=
  s.theoryTag && s.theory == 3 && s.functionTag && s.fn == 9 &&
    s.identifierTag && s.nameTag && s.definition

def Scope.enter (s : Scope) : Scope :=
  let next := {s with depth := s.depth + 1}
  match next.depth with
  | 3 => {next with theory := 0, theoryTag := false, mainTheory := false}
  | 5 => {next with fn := 0, functionTag := false, identifierTag := false, nameTag := false, definition := false}
  | 6 => {next with ident := 0}
  | 7 => {next with name := 0}
  | _ => next

def Scope.next (s : Scope) : Scope :=
  match s.depth with
  | 3 => {s with theory := min 10 (s.theory + 1)}
  | 5 => {s with fn := min 10 (s.fn + 1)}
  | 6 => {s with ident := min 10 (s.ident + 1)}
  | 7 => {s with name := min 10 (s.name + 1)}
  | _ => s

def lower (c : Nat) := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

def Scope.see (s : Scope) (w : Word) : Scope :=
  match s.depth with
  | 3 =>
    if s.theory = 0 then {s with theoryTag := w.matchesText (Tag.text .theory)}
    else if s.theory = 4 then
      {s with mainTheory := !w.long && (w.data.map lower == ascii (Tag.text .owner))}
    else s
  | 5 => if s.theory = 3 ∧ s.fn = 0 then {s with functionTag := w.matchesText (Tag.text .functionDecl)} else s
  | 6 => if s.fn = 3 ∧ s.ident = 0 then {s with identifierTag := w.matchesText (Tag.text .identifier)} else s
  | 7 =>
    if s.fn = 3 ∧ s.ident = 3 then
      if s.name = 0 then {s with nameTag := w.matchesText (Tag.text .name)}
      else if s.name = 3 then {s with definition := w.matchesText (Tag.text .definition)}
      else s
    else s
  | _ => s

/-- Scope_Event precedes Event. The theory name follows its declarations
in the actual serialization, so selection happens on exit, never on entry. -/
inductive Notice
  | beginTheory
  | endTheory (main : Bool)
  | beginLabels (location : Location)
  | label (word : Word)
  | endLabels
  | malformed

def Scope.visit (s : Scope) (t : Token) : Scope × List Notice :=
  match t.mark with
  | .leftArray | .leftObject =>
    if s.depth = 9223372036854775807 then (s, [.malformed])
    else (s.enter, if s.depth = 2 then [.beginTheory] else [])
  | .rightArray | .rightObject =>
    if s.depth = 0 then (s, [.malformed])
    else ({s with depth := s.depth - 1}, if s.depth = 3 then [.endTheory (s.theoryTag && s.mainTheory)] else [])
  | .comma => (s.next, [])
  | _ => match t with
    | .quoted w => (s.see w, [])
    | _ => (s, [])

structure Cursor where
  scope : Scope := {}
  matched : Nat := 0
  file : Word := {}
  line : Word := {}
  labelsDepth : Nat := 0
  deriving Inhabited

def Cursor.matching (s : Cursor) (t : Token) : Cursor × List Notice :=
  let expected := pattern[s.matched]?.getD .other
  let (current, fits) := match expected, t with
    | .mainFile, .quoted w => ({s with file := w}, true)
    | .lineNumber, .number w => ({s with line := w}, true)
    | _, _ => (s, t.mark == expected)
  if fits then
    if s.matched + 1 = pattern.length then
      let reset := {current with matched := 0}
      if s.scope.inBody then
        ({reset with labelsDepth := s.scope.depth}, [.beginLabels ⟨s.file, s.line⟩])
      else (reset, [])
    else ({current with matched := s.matched + 1}, [])
  else ({s with matched := if t.mark == .leftArray then 1 else 0}, [])

def Cursor.visit (s : Cursor) (t : Token) : Cursor × List Notice :=
  let (scope, first) := s.scope.visit t
  let current := {s with scope}
  if s.labelsDepth ≠ 0 then
    if t.mark == .rightArray && scope.depth < s.labelsDepth then
      ({current with labelsDepth := 0}, first ++ [.endLabels])
    else match t with
      | .quoted w => (current, if scope.depth = s.labelsDepth then first ++ [.label w] else first)
      | _ => (current, first)
  else
    let step := current.matching t
    (step.1, first ++ step.2)

def notices (s : Cursor) : List Token → List Notice
  | [] => []
  | t :: rest =>
    let step := s.visit t
    step.2 ++ notices step.1 rest

/-- A streaming visit uses the original token order and retains only the
cursor and the consumer's bounded state. The intermediate list is logical. -/
def event {α} (step : α → Notice → α) (s : Cursor × α) (t : Token) : Cursor × α :=
  let visited := s.1.visit t
  (visited.1, visited.2.foldl step s.2)

theorem split_events {α} (step : α → Notice → α) (tokens : List Token) (cursor : Cursor) (state : α) :
    (tokens.foldl (event step) (cursor, state)).2 = (notices cursor tokens).foldl step state := by
  induction tokens generalizing cursor state with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.foldl_cons, event, notices, List.foldl_append]
    exact ih _ _

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
