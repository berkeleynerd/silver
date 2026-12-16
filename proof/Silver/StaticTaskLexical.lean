module

public import Silver.StaticTaskNativeSource
public import Silver.NamesEquations
public import Silver.NamedExpressions
public import Silver.PackageBindingsSourceBridge
public import Silver.OutputLexicalSpecCertificate
public import Silver.ComposeBooleanDeclarationSource
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Native.Lexical
open PackageBindings ApplicationPackageNames
open Silver.SourceBridge (expectedTokens functionHeader procedureHeader expressionDeclaration)
open Silver.Compose.BooleanDeclarationNative.SourceChecks (ordinaryFunction)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The task readers import the same executable lexical procedures as
Silver_Names. In particular no equality for a failed Match_Identifier's
output cursor is required. Package checks retain arbitrary source bounds. -/
structure Library where
  names : Names.Native.Calls
  lexical : Names.InterpretedSource names
  packages : PackageBindings.Native.Calls
  primitives : PackageBindings.Native.Primitives packages
  equations : PackageBindings.Native.Equations packages

def concrete : Library :=
  ⟨Names.modelCalls, Names.model_interpreted, PackageBindings.Native.modelCalls,
    PackageBindings.Native.model_primitives, PackageBindings.Native.model_equations⟩

theorem Library.valid (c : Library) (text : Text) (name : NameSpan) :
    c.packages.validName text name = validName text name :=
  PackageBindings.Native.interpreted_validName c.packages c.primitives c.equations text name

theorem Library.same (c : Library) (text : Text) (left right : NameSpan) :
    c.packages.sameName text left right = sameName text left right :=
  PackageBindings.Native.interpreted_sameName c.packages c.primitives c.equations text left right

def Span (text : Source) (name : NameSpan) : Prop :=
  1 ≤ name.first ∧ name.first < name.after ∧ name.after ≤ text.length + 1

/-- On every legal Name_Is call, the lowercased byte comparison is exactly
the checked offset quantifier. The supplied Word is compared as given. -/
theorem name_is (c : Library) {text name} (valid : Names.ValidText text) (span : Span text name)
    (word : Source) (nonempty : 0 < word.length) (bounded : word.length ≤ maxSourceLength)
    (calls : Named.Expressions.Calls) :
    c.names.identifier.name text name.first name.after word =
      Named.Expressions.nameBody.eval calls {text, first := name.first, after := name.after, word} := by
  rw [c.lexical.identifier.name text valid.1 valid.2 name.first name.after word
    span.1 span.2.1 span.2.2 nonempty bounded]
  exact (Named.Expressions.name_denotation calls
    {text, first := name.first, after := name.after, word} nonempty).symm

def testName (c : Library) (text : Source) (name : NameSpan) (word : String) : Bool :=
  c.names.identifier.name text name.first name.after (word.toList.map Char.toNat)

theorem testName_eq (c : Library) {text name} (valid : Names.ValidText text) (span : Span text name)
    (word : String) (literal : Names.ValidWord word) :
    testName c text name word = Named.nameIs text name.first name.after (word.toList.map Char.toNat) := by
  have nonempty : 0 < (word.toList.map Char.toNat).length := by
    rw [List.length_map]; exact literal.1
  have bounded : (word.toList.map Char.toNat).length ≤ maxSourceLength := by
    rw [List.length_map]; exact Nat.le_trans literal.2 (by decide)
  exact (name_is c valid span _ nonempty bounded Named.Expressions.modelCalls).trans
    (Named.Expressions.name_denotation Named.Expressions.modelCalls
      {text, first := name.first, after := name.after, word := word.toList.map Char.toNat} nonempty)

/-- The invalid literal position never flows into a Cursor argument.
One past the last byte is legal for skipping, but not for indexing. -/
structure Skip where
  lower : Nat
  offset : Nat
  failure : Nat

def skip : Skip := ⟨1, 1, 0⟩

def Skip.eval (t : Skip) (c : Library) (text : Source) (pos : Nat) : Nat :=
  if ¬ (t.lower ≤ pos ∧ pos ≤ text.length + t.offset) then t.failure
  else c.names.skipTrivia text pos

def Skip.render (t : Skip) : List String :=
  expectedTokens "P : Cursor; begin if Position not in" ++ [toString t.lower] ++
  expectedTokens ".. Text'Last +" ++ [toString t.offset, "then", "return", toString t.failure] ++
  expectedTokens "; end if; P := Position; Skip_Trivia (Text, P); return P; end Next;"

theorem next_eq (c : Library) {text} (valid : Names.ValidText text) (pos : Nat) :
    skip.eval c text pos = Reader.next text pos := by
  dsimp only [skip, Skip.eval, Reader.next, Compose.skipAt]
  by_cases stop : pos = 0
  · simp [stop]
  · by_cases high : pos ≤ text.length + 1
    · have low : 1 ≤ pos := by omega
      have pass : ¬ ¬ (1 ≤ pos ∧ pos ≤ text.length + 1) := fun bad => bad ⟨low, high⟩
      rw [ite_eq_right pass, c.lexical.skipTrivia text valid pos low high,
        c.lexical.trivia text valid pos low high, ite_eq_left high, ite_eq_right stop]
    · simp [high]

theorem next_bound (text : Source) (pos : Nat) :
    Reader.next text pos = 0 ∨
    (1 ≤ Reader.next text pos ∧ pos ≤ Reader.next text pos ∧ Reader.next text pos ≤ text.length + 1) := by
  dsimp only [Reader.next, Compose.skipAt]
  split
  · rename_i bounded
    split
    · exact .inl rfl
    · have low : 1 ≤ pos := by omega
      have bounds := Cursor.triviaPosition_bounds text pos low bounded
      exact .inr ⟨Nat.le_trans low bounds.1, bounds⟩
  · exact .inl rfl

inductive ReturnSpan | absent | matched

def ReturnSpan.eval (first after : Nat) : ReturnSpan → NameSpan
  | .absent => {}
  | .matched => ⟨first, after⟩

def ReturnSpan.render : ReturnSpan → List String
  | .absent => ["packages", ".", "no_name"]
  | .matched => ["(", "first", ",", "last", ")"]

structure Identifier where
  missing : Nat
  early : ReturnSpan
  found : ReturnSpan
  failed : ReturnSpan

def identifier : Identifier := ⟨0, .absent, .matched, .absent⟩

def Identifier.eval (t : Identifier) (c : Library) (text : Source) (pos : Nat) : NameSpan :=
  let first := skip.eval c text pos
  if first = t.missing then t.early.eval first first else
  let result := c.names.matchIdentifier text first
  if result.2 then t.found.eval first result.1 else t.failed.eval first result.1

def Identifier.render (t : Identifier) : List String :=
  expectedTokens "First : constant Literal_Position := Next (Text, Position); Last : Cursor; Found : Boolean; begin" ++
  ["if", "first", "=", toString t.missing, "then", "return"] ++ t.early.render ++
  expectedTokens "; end if; Last := First; Match_Identifier (Text, Last, Found); return (if Found then" ++
  t.found.render ++ ["else"] ++ t.failed.render ++ [")", ";", "end", "identifier", ";"]

theorem identifier_eq (c : Library) {text} (valid : Names.ValidText text) (pos : Nat) :
    identifier.eval c text pos = Reader.identifier text pos := by
  dsimp only [Identifier.eval, identifier, Reader.identifier, ReturnSpan.eval, Compose.nameAfter]
  rw [next_eq c valid]
  have bounds := next_bound text pos
  generalize Reader.next text pos = first at bounds ⊢
  rcases bounds with failed | ⟨positive, _, bounded⟩
  · simp [failed]
  · have present : first ≠ 0 := Nat.ne_of_gt positive
    have result := c.lexical.identifierMatch text valid first positive bounded
    rw [Named.identifier_implementation c.names.identifier c.lexical.identifier text
      valid.1 valid.2 first positive bounded] at result
    by_cases missing : Named.identifierEnd text first = 0
    · have no : (c.names.matchIdentifier text first).2 = false := by
        simpa [missing] using result.2.1
      simp [present, no, missing]
    · have yes : (c.names.matchIdentifier text first).2 = true := by
        simpa [missing] using result.2.1
      have after := result.2.2 yes
      simp [present, yes, after, missing]

theorem identifier_span (text : Source) (pos : Nat)
    (live : (Reader.identifier text pos).first ≠ 0) : Span text (Reader.identifier text pos) := by
  dsimp only [Reader.identifier] at live ⊢
  split at live
  · exact (live rfl).elim
  · rename_i existsName
    rw [ite_eq_right existsName]
    have positive : 1 ≤ Reader.next text pos := Nat.pos_of_ne_zero live
    have same : Compose.nameAfter text (Reader.next text pos) =
        Named.identifierEnd text (Reader.next text pos) := ite_eq_right live
    rw [same] at existsName ⊢
    exact ⟨positive, Named.identifierEnd_bounds _ _ existsName⟩

/-- Name_Is is reached only after the name test, including when an earlier
keyword has already returned zero. -/
structure Word where
  absent : Nat
  failure : Nat

def word : Word := ⟨0, 0⟩

def Word.eval (t : Word) (c : Library) (text : Source) (pos : Nat) (expected : String) : Nat :=
  let name := identifier.eval c text pos
  if name.first ≠ t.absent ∧ testName c text name expected then name.after else t.failure

def Word.render (t : Word) : List String :=
  expectedTokens "Name : constant Span := Identifier (Text, Position); begin return (if Name.First /=" ++
  [toString t.absent] ++
  expectedTokens "and then Name_Is (Text, Name.First, Name.After, Expected) then Name.After else" ++
  [toString t.failure, ")", ";", "end", "word", ";"]

theorem word_eq (c : Library) {text} (valid : Names.ValidText text) (pos : Nat)
    (expected : String) (literal : Names.ValidWord expected) :
    word.eval c text pos expected = Reader.word text pos expected := by
  dsimp only [Word.eval, word, Reader.word]
  rw [identifier_eq c valid]
  by_cases live : (Reader.identifier text pos).first ≠ 0
  · rw [testName_eq c valid (identifier_span _ _ live) expected literal]
  · simp only [live, false_and, ↓reduceIte]

structure Mark where
  increment : Nat
  failure : Nat

def mark : Mark := ⟨1, 0⟩

def Mark.eval (t : Mark) (c : Library) (text : Source) (pos : Nat) (expected : Char) : Nat :=
  let p := skip.eval c text pos
  if 1 ≤ p ∧ p ≤ text.length then
    if Cursor.byteAt text p = expected.toNat then p + t.increment else t.failure
  else t.failure

def Mark.render (t : Mark) : List String :=
  expectedTokens "P : constant Literal_Position := Next (Text, Position); begin" ++
  expectedTokens "return (if P in Text'Range and then Text (P) = Expected then P +" ++
  [toString t.increment, "else", toString t.failure, ")", ";", "end", "mark", ";"]

theorem mark_eq (c : Library) {text} (valid : Names.ValidText text) (pos : Nat) (expected : Char) :
    mark.eval c text pos expected = Reader.mark text pos expected := by
  dsimp only [Mark.eval, mark, Reader.mark]
  rw [next_eq c valid]
  generalize Reader.next text pos = p
  by_cases inside : 1 ≤ p ∧ p ≤ text.length
  · have index : p - 1 < text.length := by omega
    simp only [inside.1, inside.2, true_and, ↓reduceIte, List.getElem?_eq_getElem index,
      Option.some.injEq, Cursor.byteAt, List.getD, Option.getD_some]
  · have reject : ¬ (1 ≤ p ∧ p ≤ text.length ∧ text[p-1]? = some expected.toNat) :=
      fun h => inside ⟨h.1, h.2.1⟩
    rw [ite_eq_right inside, ite_eq_right reject]

def take (c : Library) (text : Source) (pos : Nat) : Token → Nat
  | .keyword s => word.eval c text pos s
  | .mark ch => mark.eval c text pos ch

def TokenDomain : Token → Prop
  | .keyword s => Names.ValidWord s
  | .mark _ => True

theorem take_eq (c : Library) {text} (valid : Names.ValidText text) (pos : Nat) (t : Token)
    (legal : TokenDomain t) : take c text pos t = Token.take text pos t := by
  cases t with
  | keyword s => exact word_eq c valid pos s legal
  | mark ch => exact mark_eq c valid pos ch

/-- Share the actual syntax operands of the declaration and completion
footers. The semicolon must itself succeed before Next can reach EOF. -/
def close (t : Declaration) (c : Library) (text : Source) (pos : Nat) (owner : NameSpan) : Bool :=
  let name := identifier.eval c text (take c text pos t.footer)
  c.packages.sameName (metadataText text) name owner &&
    skip.eval c text (take c text name.after t.punctuation) == text.length + 1

def renderFooter (t : Declaration) : List String :=
  expectedTokens "Name : constant Span := Identifier (Text," ++
  StaticTasks.Native.render "Position" [t.footer] ++
  expectedTokens "); begin return Packages.Same_Name (Text, Name, Unit_Name) and then Next (Text," ++
  StaticTasks.Native.render "Name.After" [t.punctuation] ++
  expectedTokens ") = Text'Last + 1; end Footer;"

theorem footer_eq (c : Library) {text} (valid : Names.ValidText text) (pos : Nat) (owner : NameSpan) :
    close declaration c text pos owner = Reader.footer text pos owner := by
  dsimp only [close, declaration, take]
  rw [word_eq c valid pos "end" (by decide), identifier_eq c valid, c.same,
    mark_eq c valid, next_eq c valid] <;> rfl

inductive Clause
  | valid
  | notForbidden
  | apartUnit
  | apartObject
  | apartLiteral (spelling : String)

def Clause.eval (c : Library) (text : Text) (name unitName objectName : NameSpan) : Clause → Bool
  | .valid => c.packages.validName text name
  | .notForbidden => !c.names.identifier.forbidden text.bytes name.first name.after
  | .apartUnit => !c.packages.sameName text name unitName
  | .apartObject => !c.packages.sameName text name objectName
  | .apartLiteral s => !testName c text.bytes name s

def Clause.render : Clause → List String
  | .valid => expectedTokens "Packages.Valid_Name (Text, Name)"
  | .notForbidden => expectedTokens "not Forbidden_Name (Text, Name.First, Name.After)"
  | .apartUnit => expectedTokens "not Packages.Same_Name (Text, Name, Unit_Name)"
  | .apartObject => expectedTokens "not Packages.Same_Name (Text, Name, Object_Name)"
  | .apartLiteral s =>
    expectedTokens "not Name_Is (Text, Name.First, Name.After," ++ ["\"" ++ s ++ "\"", ")"]

def clauses : List Clause :=
  [.valid, .notForbidden, .apartUnit, .apartObject, .apartLiteral "boolean",
    .apartLiteral "integer", .apartLiteral "true", .apartLiteral "false"]

def allowed (c : Library) (text : Text) (name unitName objectName : NameSpan) : Bool :=
  clauses.all (Clause.eval c text name unitName objectName)

def renderAllowed : List String :=
  ((clauses.map Clause.render).intersperse ["and", "then"]).flatten

theorem allowed_bytes (c : Library) (text : Source) (name unitName objectName : NameSpan) :
    allowed c (metadataText text) name unitName objectName = Reader.allowed text name unitName objectName := by
  simp only [allowed, clauses, List.all_cons, List.all_nil, Clause.eval, c.valid, c.same, Bool.and_true]
  by_cases live : validName (metadataText text) name = true
  · have bounds := live
    simp only [validName, metadataText, Bool.and_eq_true, decide_eq_true_eq] at bounds
    have valid : Names.ValidText text := ⟨bounds.1.2.1, bounds.1.2.2.1⟩
    have span : Span text name := bounds.1.2.2.2
    have forbidden := Named.forbidden_implementation c.names.identifier c.lexical.identifier text
      valid.1 valid.2 name.first name.after span.1 span.2.1 span.2.2
    simp only [metadataText, Reader.allowed, forbidden, testName_eq c valid span "boolean" (by decide),
      testName_eq c valid span "integer" (by decide), testName_eq c valid span "true" (by decide),
      testName_eq c valid span "false" (by decide), List.any_cons, List.any_nil, Bool.or_false,
      Bool.not_or, Bool.and_assoc]
  · simp [Reader.allowed, Bool.eq_false_iff.mpr live]

/-- Allowed has no precondition. Valid_Name must establish both the
source and the candidate span before any lexical comparison. Arbitrary
unit and protected names are legal inputs even on the positive arm. -/
theorem allowed_eq (c : Library) (text : Text) (name unitName objectName : NameSpan) :
    allowed c text name unitName objectName =
      (if text.first = 1 then Reader.allowed text.bytes name unitName objectName else false) := by
  rcases text with ⟨first, bytes⟩
  by_cases origin : first = 1
  · subst first
    exact allowed_bytes c bytes name unitName objectName
  · simp [allowed, clauses, List.all_cons, Clause.eval, c.valid, origin, validName]

/-- No lower-bound assumption is needed for a zero cursor. The native
early returns do not call Skip_Trivia or Match_Identifier in this case. -/
theorem zero (c : Library) (text : Source) (expected : String) (ch : Char) (owner : NameSpan) :
    skip.eval c text 0 = 0 ∧ identifier.eval c text 0 = {} ∧
    word.eval c text 0 expected = 0 ∧ mark.eval c text 0 ch = 0 ∧
    close declaration c text 0 owner = false := by
  have stop : skip.eval c text 0 = 0 := by simp [Skip.eval, skip]
  have absent : identifier.eval c text 0 = {} := by
    simp [Identifier.eval, identifier, ReturnSpan.eval, stop]
  have failed (s : String) : word.eval c text 0 s = 0 := by
    simp [Word.eval, word, absent]
  refine ⟨stop, absent, failed expected, ?_, ?_⟩
  · simp [Mark.eval, mark, stop]
  · simp [close, declaration, take, failed, absent, c.same, sameName, validName]

/-- The return before the worker loop covers every empty and mismatched
prefix, including a malformed supplied declaration list. -/
inductive Reject
  | noDeclarations | incomplete | extraRoutine | extraState

def Reject.eval (ds : List NameSpan) (info : Metadata) : Reject → Bool
  | .noDeclarations => ds.isEmpty
  | .incomplete => info.completed != info.protectedRoutineCount
  | .extraRoutine => info.routines.length != info.protectedRoutineCount
  | .extraState => info.states.length != info.protectedStateCount

def Reject.render : Reject → List String
  | .noDeclarations => expectedTokens "Declared.Count = 0"
  | .incomplete => expectedTokens "Info.Completed /= Info.Protected_Routine_Count"
  | .extraRoutine => expectedTokens "Info.Routine_Count /= Info.Protected_Routine_Count"
  | .extraState => expectedTokens "Info.State_Count /= Info.Protected_State_Count"

def failures : List Reject := [.noDeclarations, .incomplete, .extraRoutine, .extraState]

def read (text : Source) (start : Nat) (info : Metadata) (ds : List NameSpan) : List Reader.Worker :=
  if failures.any (Reject.eval ds info) then []
  else (loop.run text info ds start).getD []

theorem read_eq (text : Source) (start : Nat) (info : Metadata) (ds : List NameSpan) :
    read text start info ds = Reader.completions text start info ds := by
  simp only [read, failures, List.any_cons, List.any_nil, Bool.or_false, Reject.eval,
    Bool.or_assoc, run_eq, Reader.completions]

def renderCompletions : List String :=
  expectedTokens "Result : Topology; P : Literal_Position := Start; Item : Worker; begin if" ++
  ((failures.map Reject.render).intersperse ["or", "else"]).flatten ++
  expectedTokens "then return Empty; end if; for I in 1 .. Declared.Count loop" ++
  expectedTokens "pragma Loop_Invariant (for all J in 1 .. I - 1 =>" ++
  expectedTokens "Result.Items (J).Target in 1 .. Info.Protected_Routine_Count);" ++
  loop.render ++
  expectedTokens "end loop; if not Footer (Text, P, (Info.Name_First, Info.Name_After)) then return Empty; end if;" ++
  expectedTokens "Result.Count := Declared.Count; return Result; end Completions;"

/-- The two slots of Worker_Index are unrolled in order. The second
candidate and its duplicate check occur only after a failed first footer.
No partial array escapes the final failed footer. -/
def declarations (c : Library) (text : Source) (start : Nat) (info : Metadata) : List NameSpan :=
  let original := metadataText text
  let owner : NameSpan := ⟨info.nameFirst, info.nameAfter⟩
  if !info.exports.isEmpty || info.protectedRoutineCount == 0 ||
      info.protectedRoutineCount != info.routines.length ||
      !c.packages.validName original info.protectedObject then [] else
  let first := identifier.eval c text (word.eval c text start "task")
  if !allowed c original first owner info.protectedObject then [] else
  let p := mark.eval c text first.after ';'
  if close declaration c text p owner then [first] else
  let second := identifier.eval c text (word.eval c text p "task")
  if !allowed c original second owner info.protectedObject ||
      c.packages.sameName original second first then [] else
  let p := mark.eval c text second.after ';'
  if close declaration c text p owner then [first, second] else []

private theorem second_slot (permitted repeated closed : Bool) (a b : NameSpan) :
    (if !permitted || repeated then [] else if closed then [a, b] else []) =
    (if permitted && !repeated && closed then [a, b] else []) := by
  cases permitted <;> cases repeated <;> cases closed <;> rfl

theorem declarations_eq (c : Library) {text} (valid : Names.ValidText text) (start : Nat)
    (info : Metadata) : declarations c text start info = Reader.declarations text start info := by
  have task (pos : Nat) := word_eq c valid pos "task" (by decide)
  simp only [declarations, c.valid, task, identifier_eq c valid, allowed_bytes,
    mark_eq c valid, footer_eq c valid, c.same, second_slot, Reader.declarations, Reader.chooseDeclarations]

def skipContract : List String :=
  expectedTokens "(Text : String; Position : in out Cursor) with Global => null," ++
  expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1," ++
  expectedTokens "Post => (Static => Position in Position'Old .. Text'Last + 1 and then Position = Trivia_End (Text, Position'Old))"

def matchContract : List String :=
  expectedTokens "(Text : String; Position : in out Cursor; Matched : out Boolean) with Global => null," ++
  expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1," ++
  expectedTokens "Post => (Static => Position <= Text'Last + 1 and then Matched = (Identifier_End (Text, Position'Old) /= 0)" ++
  expectedTokens "and then (if Matched then Position = Identifier_End (Text, Position'Old)))"

def nameContract : List String :=
  expectedTokens "(Text : String; First, After : Cursor; Word : String) return Boolean with Global => null," ++
  expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then First < After" ++
  expectedTokens "and then After <= Text'Last + 1 and then Word'First = 1 and then Word'Length in 1 .. Max_Source_Length"

/-- Only the task package, the common lexical specification and the
existing metadata helper checks are needed. The task package check
also fixes every header, default, declaration-loop test and named return. -/
structure Checked : Prop where
  taskSpec : Silver.Source.lex Silver.Source.staticTasksSpec = some (specification 2)
  taskBody : Silver.Source.lex Silver.Source.staticTasksBody = some (implementation 2 declaration lookup loop)
  lexical : Silver.Source.lex Silver.Source.outputLexicalSpec = some Silver.Source.outputLexicalSpecTokens
  packages : PackageBindings.SourceBridge.CheckedSource
  trivia : procedureHeader "skip_trivia" ";" Silver.Source.outputLexicalSpecTokens = some skipContract
  matching : procedureHeader "match_identifier" ";" Silver.Source.outputLexicalSpecTokens = some matchContract
  nameHeader : functionHeader "name_is" ";" Silver.Source.outputLexicalSpecTokens = some nameContract
  name : Silver.Source.expressionBody "name_is" Silver.Source.outputLexicalSpecTokens =
    some Named.Expressions.nameBody.render
  skipBody : ordinaryFunction "next" Silver.Source.staticTasksBodyTokens = some skip.render
  capture : ordinaryFunction "identifier" Silver.Source.staticTasksBodyTokens = some identifier.render
  keyword : ordinaryFunction "word" Silver.Source.staticTasksBodyTokens = some word.render
  punctuation : ordinaryFunction "mark" Silver.Source.staticTasksBodyTokens = some mark.render
  footer : ordinaryFunction "footer" Silver.Source.staticTasksBodyTokens = some (renderFooter declaration)
  permitted : expressionDeclaration "allowed" Silver.Source.staticTasksBodyTokens =
    some (renderAllowed, expectedTokens "with Global => null")
  completions : ordinaryFunction "completions" Silver.Source.staticTasksBodyTokens = some renderCompletions

theorem checked : Checked where
  taskSpec := specification_checked
  taskBody := implementation_checked
  lexical := Silver.Source.outputLexicalSpecTokens_correct
  packages := PackageBindings.SourceBridge.checked_source
  trivia := by decide +kernel
  matching := by decide +kernel
  nameHeader := by decide +kernel
  name := by decide +kernel
  skipBody := by decide +kernel
  capture := by decide +kernel
  keyword := by decide +kernel
  punctuation := by decide +kernel
  footer := by decide +kernel
  permitted := by decide +kernel
  completions := by decide +kernel

/-- Neither membership nor successful matching is an input. Position
ranges over all naturals, including zero and past the end of the unit. -/
theorem correspondence (c : Library) :
    Checked ∧
    (∀ text name owner objectName, allowed c text name owner objectName =
      if text.first = 1 then Reader.allowed text.bytes name owner objectName else false) ∧
    ∀ text, Names.ValidText text → ∀ pos,
      skip.eval c text pos = Reader.next text pos ∧
      identifier.eval c text pos = Reader.identifier text pos ∧
      (∀ s, Names.ValidWord s → word.eval c text pos s = Reader.word text pos s) ∧
      (∀ ch, mark.eval c text pos ch = Reader.mark text pos ch) ∧
      (∀ owner, close declaration c text pos owner = Reader.footer text pos owner) ∧
      (∀ info, declarations c text pos info = Reader.declarations text pos info) ∧
      ∀ info ds, read text pos info ds = Reader.completions text pos info ds :=
  ⟨checked, allowed_eq c, fun _ valid pos =>
    ⟨next_eq c valid pos, identifier_eq c valid pos, word_eq c valid pos, mark_eq c valid pos,
      footer_eq c valid pos, declarations_eq c valid pos, read_eq _ pos⟩⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Native.Lexical
