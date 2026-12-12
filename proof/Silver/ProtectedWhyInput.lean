module

public import Silver.ImageModelDocumentFinish
public import Silver.ImageModelTemplateData

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
open ImageModel

/-- The spelling table is shared by the recognizer and the reconstruction
of the actual Ceiling_Goal, Scope_Event and Model_Byte bodies. -/
inductive Tag
  | check | kind | file | assertion | location | main | label | annotation
  | theory | owner | functionDecl | identifier | name | definition

def Tag.text : Tag → String
  | .check => "GP_Check:"
  | .kind => ":VC_CEILING_PRIORITY_PROTOCOL:"
  | .file => "main.adb:"
  | .assertion => "W_ASSERT"
  | .location => "W_LOC_LABEL"
  | .main => "main.adb"
  | .label => "W_LABEL"
  | .annotation => "vc:annotation"
  | .theory => "W_THEORY_DECLARATION"
  | .owner => "main__subprogram_def"
  | .functionDecl => "W_FUNCTION_DECL"
  | .identifier => "W_IDENTIFIER"
  | .name => "W_NAME"
  | .definition => "def"

/-- Both readers consume the same bytes. The existing Image pass runs even
when there is no occurrence of Integer'Image and even if a label was found. -/
def imageCheck (bytes : List Nat) : Bool :=
  let last := bytes.foldl (ScannerNative.consume (Core.modelHelpers Templates.tables)) {}
  decide ((FinishNative.model last.finishView).kind ≠ .invalid)

structure Document (bytes : List Nat) where
  syntaxTree : JSON.DocumentSpan
  bytesOf : bytes = syntaxTree.bytes
  room : bytes.length ≤ 9223372036854775807
  depth : ∀ entry ∈ syntaxTree.entries,
    3 + (JSON.fieldsBytes entry.span.spans).length ≤ 9223372036854775807
  producer : ScannerNative.ProducerEnvelope Templates.tables syntaxTree

theorem Document.valid_image {bytes} (document : Document bytes) : imageCheck bytes = true := by
  have size := document.room
  rw [document.bytesOf] at size ⊢
  have finished := ScannerNative.document_finishes Templates.tables document.syntaxTree
    size document.depth document.producer
  apply decide_eq_true
  by_cases present : ScannerNative.SelectedPresent document.syntaxTree.entries .image
  · rw [finished.1 present]
    decide
  · rw [finished.2 present]
    decide

/-- The discarded suffix is unobservable after the native Long bit is
set. Keep the first bytes, since GP_Check registration examines them even
when location decoding must fail. -/
structure Word where
  data : List Nat := []
  long : Bool := false
  deriving Repr, DecidableEq, Inhabited

def Word.append (value : Word) (c : Nat) : Word :=
  if value.data.length = 4112 then {value with long := true}
  else {value with data := value.data ++ [c]}

def Word.matchesText (value : Word) (text : String) : Bool :=
  !value.long && value.data == JSON.ascii text

inductive Token
  | quoted (word : Word)
  | number (word : Word)
  | punctuation (c : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Lexer
  | between
  | digits (pending : Word)
  | quoted (pending : Word) (escaped : Bool)
  deriving Repr, DecidableEq, Inhabited

def digit (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57)

def gap (c : Nat) : Bool := c == 32 || c == 9 || c == 10 || c == 13

/-- The current byte may finish a number and supply the next delimiter.
A bracket in literal text contributes no structural event. Backslash
escapes consume the following byte and invalidate exact token matching. -/
def delimiter (c : Nat) : Lexer × List Token :=
  if c = 34 then (.quoted {} false, [])
  else if gap c then (.between, [])
  else (.between, [.punctuation c])

def lexByte : Lexer → Nat → Lexer × List Token
  | .quoted word true, _ => (.quoted word false, [])
  | .quoted word false, c =>
    if c = 92 then (.quoted {word with long := true} true, [])
    else if c = 34 then (.between, [.quoted word])
    else (.quoted (word.append c) false, [])
  | .between, c => if digit c then (.digits (Word.append {} c), []) else delimiter c
  | .digits word, c =>
    if digit c then (.digits (word.append c), [])
    else let next := delimiter c
         (next.1, .number word :: next.2)

def tokenize (initial : Lexer) : List Nat → Lexer × List Token
  | [] => (initial, [])
  | c :: rest =>
    let step := lexByte initial c
    let later := tokenize step.1 rest
    (later.1, step.2 ++ later.2)

/-- Operational byte traversal with the callback of Model_Byte. -/
def consume {α} (event : α → Token → α) (state : Lexer × α) (byte : Nat) : Lexer × α :=
  let step := lexByte state.1 byte
  (step.1, step.2.foldl event state.2)

/-- Token analysis can be done separately, without reordering adjacent
events or conflating matching strings with syntax. -/
theorem split_stream {α} (event : α → Token → α) (bytes : List Nat) (initial : Lexer) (state : α) :
    let stream := tokenize initial bytes
    bytes.foldl (consume event) (initial, state) = (stream.1, stream.2.foldl event state) := by
  induction bytes generalizing initial state with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons, consume, tokenize, List.foldl_append]
    exact ih _ _

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
