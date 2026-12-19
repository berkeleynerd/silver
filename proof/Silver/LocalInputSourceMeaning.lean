module

public import Silver.LocalInputSourceRender
public import Silver.LocalInputSourceStorage
public import Silver.SourceDeclarations
public import Silver.OutputLexicalSpecCertificate

@[expose] public section
noncomputable section

namespace Silver.LocalInput.Scanner.Native

open Silver.SourceBridge (expectedTokens functionHeader procedureHeader)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def skipContract : List String :=
  expectedTokens "(Text : String; Position : in out Cursor) with Global => null," ++
  expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1," ++
  expectedTokens "Post => (Static => Position in Position'Old .. Text'Last + 1 and then Position = Trivia_End (Text, Position'Old))"

def identifierContract : List String :=
  expectedTokens "(Text : String; Position : in out Cursor; Matched : out Boolean) with Global => null," ++
  expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1," ++
  expectedTokens "Post => (Static => Position <= Text'Last + 1 and then Matched = (Identifier_End (Text, Position'Old) /= 0)" ++
  expectedTokens "and then (if Matched then Position = Identifier_End (Text, Position'Old)))"

def capacityContract : List String :=
  expectedTokens "(Text : String; Position : Cursor) return Decimal_Result with Global => null," ++
  expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1," ++
  expectedTokens "Post => (Static => Read_Capacity'Result = Decimal_At (Text, Position))"

def literalContract : List String :=
  expectedTokens "(Text : String; Position : in out Cursor; Matched : out Boolean; Length : out Capacity_Value)" ++
  expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
  expectedTokens "and then Position <= Text'Last + 1, Post => (Static => Position <= Text'Last + 1 and then Matched =" ++
  expectedTokens "(Position'Old <= Text'Last and then Text (Position'Old) = Character'Val (34)" ++
  expectedTokens "and then Literal_End (Text, Position'Old + 1) /= 0) and then (if Matched then" ++
  expectedTokens "Position = Literal_End (Text, Position'Old + 1) and then Length = Literal_Length (Text, Position'Old + 1)))"

/-- Both original units and all four
executable refinements used in the new reader. None depends on a successful
program, a chosen input stream or a prover result for the submitted Main. -/
structure Rendered : Prop where
  spec : Source.inputProfileSpec = String.ofList (specification plan)
  body : Source.inputProfileBody = String.ofList (implementation plan codes casesTable tests)
  tokens : Source.lex Source.outputLexicalSpec = some Source.outputLexicalSpecTokens
  skip : procedureHeader "skip_trivia" ";" Source.outputLexicalSpecTokens = some skipContract
  capture : procedureHeader "match_identifier" ";" Source.outputLexicalSpecTokens = some identifierContract
  capacity : functionHeader "read_capacity" ";" Source.outputLexicalSpecTokens = some capacityContract
  literal : procedureHeader "match_sized_literal" ";" Source.outputLexicalSpecTokens = some literalContract

theorem rendered : Rendered where
  spec := specification_exact
  body := implementation_exact
  tokens := Source.outputLexicalSpecTokens_correct
  skip := by decide +kernel
  capture := by decide +kernel
  capacity := by decide +kernel
  literal := by decide +kernel

/-- A source interpretation is parameterized only by the retained lexical
helpers and their executable contracts. The input profile's grammar,
scanner, stack updates, flags and executable loop are interpreted here. -/
def analyze (c : Library) (t : Text) := run plan casesTable tests c t

theorem analyze_eq (c : Library) (t : Text) :
    analyze c t = Scanner.analyze t.bytes := model_eq c t

theorem event_eq (c : Library) (t : Source) (valid : Names.ValidText t) (s : State) :
    plan.readEvent (helpers c t) t.length s = erase (readEvent t s) ∧
    plan.step casesTable (helpers c t) t s = step t s := by
  rw [helpers_eq, leaves_eq c valid]
  exact ⟨readEvent_eq t s, step_eq t s⟩

theorem accepted (c : Library) (t : Text) :
    (analyze c t).1 = true ↔ ∃ p, Reading t.bytes p := by
  rw [analyze_eq, accepted_iff]
  exact exists_congr (fun _ => reading_iff.symm)

theorem accepted_program (c : Library) (t : Text) (ok : (analyze c t).1 = true) :
    ∃ p, Reading t.bytes p ∧ (∀ q, Reading t.bytes q → q = p) ∧ Prefix t.bytes ∧
      p.Valid ∧ (analyze c t).2 = p.body.outputs := by
  obtain ⟨p, reading⟩ := (accepted c t).mp ok
  have parsed := decoded (reading_iff.mp reading)
  rw [analyze_eq]
  exact ⟨p, reading, fun _ q => unique q reading, parsed⟩

theorem output (c : Library) (t : Text) :
    (analyze c t).2 = true ↔ ∃ p, Reading t.bytes p ∧ p.body.outputs = true := by
  rw [analyze_eq, output_iff]

end Silver.LocalInput.Scanner.Native
