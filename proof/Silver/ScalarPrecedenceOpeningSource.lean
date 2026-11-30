module

public import Silver.ScalarArrayAttributeNative
public import Silver.ScalarPrecedenceReaderGroups
public import Silver.SourceDeclarations
import all Init.Data.Repr

@[expose] public section

/-! `Read_Openings` refines `Openings_Model` in the verified Ada contract. Its
recursive body advances on the actual `Symbol` result and carries every legal
accumulated count. Positive source cursors delimit the public native domain. -/
namespace Silver.ScalarExpression.Native.OpeningSource
open Silver.SourceBridge Precedence

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option backward.dsimp.instances true

def body : Expr .openingRun :=
  let text : Expr .source := .variable "text"
  let current : Expr .openingRun := .variable "current"
  let after : Expr .number := .variable "after"
  .locals <| .local "after" ["literal_position"]
    (apply3 (.function .symbol) text (.field .openingPosition current) (.characterVal 40)) <|
    .group <| .ite (.eq after (.number 0)) current
      (apply2 (.function .openingsModel) text (.opening after (.add (.field .openingAdditional current) (.number 1))))

def initial : Expr .openingRun :=
  apply2 (.function .openingsModel) (.variable "text") (.opening (.variable "position") (.number 0))

def modelHeader := expectedTokens "(Text : String; Current : Opening_Run) return Opening_Run"
def executableHeader := expectedTokens "(Text : String; Position : Cursor) return Opening_Run"

def modelContract := modelHeader ++ expectedTokens
  "with Ghost => Static, Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Current.Position <= Text'Last + 1 and then Current.Additional < Current.Position, Post => Openings_Model'Result.Position in Current.Position .. Text'Last + 1 and then Openings_Model'Result.Additional in Current.Additional .. Current.Additional + (Openings_Model'Result.Position - Current.Position), Subprogram_Variant => (Decreases => (Text'Last + 1) - Current.Position)"

def executableContract := executableHeader ++ expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1, Post => (Runtime => Read_Openings'Result.Position in Position .. Text'Last + 1 and then Read_Openings'Result.Additional <= Read_Openings'Result.Position - Position, Static => Read_Openings'Result =" ++ initial.render ++ [")"]

structure Checked (spec implementation : List String) : Prop where
  record : Silver.Lexical.SourceBridge.recordDeclaration "opening_run" spec = some (expectedTokens
    "record Position : Cursor; Additional : Natural range 0 .. Max_Source_Length; end record")
  modelSpec : functionHeader "openings_model" ";" spec = some modelContract
  executableSpec : functionHeader "read_openings" ";" spec = some executableContract
  modelBodyHeader : functionHeader "openings_model" "is" implementation = some modelHeader
  executableBodyHeader : functionHeader "read_openings" "is" implementation = some executableHeader
  definition : Source.expressionBody "openings_model" implementation = some body.render
  modelTree : body.wellFormed = true ∧ body.scoped [("text", .source), ("current", .openingRun)] = true
  initialTree : initial.wellFormed = true ∧ initial.scoped [("text", .source), ("position", .number)] = true

def reviewedSpec : List String :=
  ["type", "opening_run", "is", "record", "position", ":", "cursor", ";", "additional", ":",
   "natural", "range", "0", "..", "max_source_length", ";", "end", "record", ";", "function",
   "openings_model", "(", "text", ":", "string", ";", "current", ":", "opening_run", ")", "return",
   "opening_run", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>",
   "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..",
   "max_source_length", "and", "then", "current", ".", "position", "<=", "text", "'", "last", "+",
   "1", "and", "then", "current", ".", "additional", "<", "current", ".", "position", ",", "post",
   "=>", "openings_model", "'", "result", ".", "position", "in", "current", ".", "position", "..",
   "text", "'", "last", "+", "1", "and", "then", "openings_model", "'", "result", ".", "additional",
   "in", "current", ".", "additional", "..", "current", ".", "additional", "+", "(",
   "openings_model", "'", "result", ".", "position", "-", "current", ".", "position", ")", ",",
   "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'", "last", "+", "1", ")", "-",
   "current", ".", "position", ")", ";", "function", "read_openings", "(", "text", ":", "string",
   ";", "position", ":", "cursor", ")", "return", "opening_run", "with", "global", "=>", "null", ",",
   "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1",
   "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",",
   "post", "=>", "(", "runtime", "=>", "read_openings", "'", "result", ".", "position", "in",
   "position", "..", "text", "'", "last", "+", "1", "and", "then", "read_openings", "'", "result",
   ".", "additional", "<=", "read_openings", "'", "result", ".", "position", "-", "position", ",",
   "static", "=>", "read_openings", "'", "result", "=", "openings_model", "(", "text", ",", "(",
   "position", ",", "0", ")", ")", ")", ";"]

def reviewedBody : List String :=
  ["function", "openings_model", "(", "text", ":", "string", ";", "current", ":", "opening_run", ")",
   "return", "opening_run", "is", "(", "declare", "after", ":", "constant", "literal_position", ":=",
   "symbol", "(", "text", ",", "current", ".", "position", ",", "character", "'", "val", "(", "40",
   ")", ")", ";", "begin", "(", "if", "after", "=", "0", "then", "current", "else", "openings_model",
   "(", "text", ",", "(", "after", ",", "current", ".", "additional", "+", "1", ")", ")", ")", ")",
   ";", "function", "read_openings", "(", "text", ":", "string", ";", "position", ":", "cursor", ")",
   "return", "opening_run", "is"]

theorem reviewed_checked : Checked reviewedSpec reviewedBody := by constructor <;> decide +kernel

structure Interpreted (calls : Calls) : Prop where
  model : ∀ text, ValidText text → ∀ current : OpeningRun, current.position ≤ text.length + 1 →
    current.additional < current.position → calls.openingsModel text current = body.eval calls ({text, opening := current} : Context).locals
  executable : ∀ text, ValidText text → ∀ p, 0 < p → p ≤ text.length + 1 →
    calls.readOpenings text p = initial.eval calls ({text, position := p} : Context).locals

theorem body_equation (calls : Calls) (text : Source) (current : OpeningRun) :
    body.eval calls ({text, opening := current} : Context).locals =
      let after := calls.symbol text current.position 40
      if after = 0 then current else calls.openingsModel text ⟨after, current.additional + 1⟩ := by
  dsimp +instances only [body, Expr.eval, Context.locals, Calls.get, Field.get, apply3, apply2, Locals.set]
  simp

theorem initial_equation (calls : Calls) (text : Source) (p : Nat) :
    initial.eval calls ({text, position := p} : Context).locals = calls.openingsModel text ⟨p, 0⟩ := rfl

theorem interpreted_model (calls : Calls) (source : Interpreted calls) (text : Source) (valid : ValidText text)
    (token : ∀ p, p ≤ text.length + 1 → calls.symbol text p 40 = symbol text p 40)
    (current : OpeningRun) (bounded : current.position ≤ text.length + 1) (count : current.additional < current.position) :
    calls.openingsModel text current = openings text current.position current.additional bounded := by
  rw [source.model text valid current bounded count, body_equation, token _ bounded, openings]
  dsimp only
  by_cases found : symbol text current.position 40 ≠ 0
  · have span := symbol_bounds bounded found
    rw [ite_eq_right found, dite_eq_left found]
    exact interpreted_model calls source text valid token
      ⟨symbol text current.position 40, current.additional + 1⟩ span.2
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt count) span.1)
  · have stopped : symbol text current.position 40 = 0 := by simpa using found
    rw [ite_eq_left stopped, dite_eq_right found]
termination_by text.length + 1 - current.position
decreasing_by have := symbol_bounds bounded found; omega

theorem interpreted_read (calls : Calls) (source : Interpreted calls) (text : Source) (valid : ValidText text)
    (token : ∀ p, p ≤ text.length + 1 → calls.symbol text p 40 = symbol text p 40)
    (p : Nat) (positive : 0 < p) (bounded : p ≤ text.length + 1) :
    calls.readOpenings text p = openings text p 0 bounded := by
  rw [source.executable text valid p positive bounded, initial_equation]
  exact interpreted_model calls source text valid token ⟨p, 0⟩ bounded positive

/-- Feed the actual scanner's cursor and accumulated count into the checked
group continuation. Its result is the recursive syntax at the original cursor. -/
theorem interpreted_group {Mode : Type} {text : Source} (calls : Calls) (source : Interpreted calls)
    (valid : ValidText text) (token : ∀ p, p ≤ text.length + 1 → calls.symbol text p 40 = symbol text p 40)
    {atoms : AtomReader Mode} (leaf : LeafCalls text atoms) (mode : Mode) (names : Environment)
    (boundsAt : Integer.Ranges) (p : Nat) (positive : 0 < p) (bounded : p ≤ text.length + 1) :
    let run := calls.readOpenings text p
    let primary := fun i => summarizeIn names boundsAt (fullPrimary text atoms mode i)
    checkedGroupTail text (checkedFactor text primary) (checkedTerm text primary) run.additional
      (summarizeIn names boundsAt (fullChild text atoms mode run.position)) =
      closeResult text (summarizeIn names boundsAt (fullChild text atoms mode p)) := by
  rw [interpreted_read calls source text valid token p positive bounded]
  exact groupedRead_correct leaf mode names boundsAt p bounded

theorem model_interpreted : Interpreted modelCalls where
  model := by
    intro text _ current bounded _
    rw [body_equation]
    change collectOpenings text current =
      if symbol text current.position 40 = 0 then current
      else collectOpenings text ⟨symbol text current.position 40, current.additional + 1⟩
    rw [collectOpenings, dite_eq_left bounded, openings]
    by_cases found : symbol text current.position 40 ≠ 0
    · have span := symbol_bounds bounded found
      rw [dite_eq_left found, ite_eq_right found, collectOpenings, dite_eq_left span.2]
    · have stopped : symbol text current.position 40 = 0 := by simpa using found
      rw [dite_eq_right found, ite_eq_left stopped]
  executable := fun _ _ _ _ _ => rfl

end Silver.ScalarExpression.Native.OpeningSource
