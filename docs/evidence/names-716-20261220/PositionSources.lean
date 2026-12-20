module

public import Silver.PositionMeaning
public import Silver.TrialChecks
public import Silver.TrialProfile
public import Silver.TrialLexical
public import Silver.NamedSourceBridge
public import Silver.ScalarsNativeSourceChecks
import all Init.Data.Repr

@[expose] public section

namespace Silver.PositionSources
open Silver.SourceBridge Silver.ProcedureBindings.Native.Relative

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Select declarations and bodies independently. Cursor excludes zero.
    The metadata fields can be zero or exceed the actual text length. -/
abbrev NameChecks (lexical : Source.Tokens) (bound : String) : Prop :=
  Lexical.SourceBridge.subtypeDeclaration "cursor" lexical =
    some (expectedTokens "Positive range 1 .." ++ [bound, "+", "1"]) ∧
  Lexical.SourceBridge.subtypeDeclaration "literal_position" lexical =
    some (expectedTokens "Natural range 0 .." ++ [bound, "+", "1"]) ∧
  Lexical.SourceBridge.subtypeDeclaration "capacity_value" lexical =
    some (expectedTokens "Natural range 0 .. Max_Source_Length") ∧
  functionHeader "equal_name" ";" lexical =
    some (expectedTokens "(Text : String; Left_First, Left_After, Right_First, Right_After : Cursor) return Boolean with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .." ++
      [bound] ++ expectedTokens "and then Left_First < Left_After and then Left_After <= Text'Last + 1 and then Right_First < Right_After and then Right_After <= Text'Last + 1") ∧
  functionHeader "equal_name" "is" lexical =
    some (expectedTokens "(Text : String; Left_First, Left_After, Right_First, Right_After : Cursor) return Boolean") ∧
  functionHeader "valid_name_state" ";" lexical =
    some (expectedTokens "(Text : String; First, After : Literal_Position) return Boolean with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .." ++ [bound]) ∧
  functionHeader "valid_name_state" "is" lexical =
    some (expectedTokens "(Text : String; First, After : Literal_Position) return Boolean") ∧
  Named.Expressions.equalBody.wellFormed = true ∧
  Named.Expressions.stateBody.wellFormed = true ∧
  Source.expressionBody "equal_name" lexical = some Named.Expressions.equalBody.render ∧
  Source.expressionBody "valid_name_state" lexical = some Named.Expressions.stateBody.render

theorem current_names : NameChecks Source.outputLexicalSpecTokens "max_source_length" := by
  unfold NameChecks
  repeat' apply And.intro
  all_goals decide +kernel

theorem trial_names : NameChecks Source.trialLexicalTokens "fixture_max_length" := by
  unfold NameChecks
  repeat' apply And.intro
  all_goals decide +kernel

/-- Unchanged files are checked against the production certificates. The
    replay also compares these files byte for byte in the refined workspace. -/
structure Common : Prop where
  implementation : Source.lex Source.procedureBindingsBody = some Source.procedureBindingsBodyTokens
  scalars : Integer.NativeSourceChecks.CheckedSource
  profile : Source.lex Source.profileBody = some Source.bodyTokens
  lowercase : NumericTranslation "lowercase" Expressions.lowercaseBody
  lowercaseHeader : functionHeader "lowercase" "is" Source.bodyTokens =
    some (expectedTokens "(Item : Character) return Character")
  capacity : ProcedureBindings.maxProcedures = 141 ∧ ProcedureBindings.maxFormals = 585

theorem common : Common :=
  ⟨Source.procedureBindingsBodyTokens_correct, Integer.NativeSourceChecks.checked_source,
    Source.bodyTokens_correct, actual_lowercase, actual_primitive_headers.2.2.2.2.1, by decide⟩

structure Production : Prop where
  unchanged : Common
  profile : Source.lex Source.profileSpec = some Source.specTokens
  profileLimit : Source.declaration "max_source_length" Source.specTokens =
    some ["constant", "positive", ":=", "4_096"]
  lexical : Source.lex Source.outputLexicalSpec = some Source.outputLexicalSpecTokens
  names : NameChecks Source.outputLexicalSpecTokens "max_source_length"
  bindings : Source.lex Source.procedureBindingsSpec = some Source.procedureBindingsSpecTokens
  checked : ProcedureBindings.SourceChecks.CheckedSource

theorem production : Production :=
  ⟨common, Source.specTokens_correct, actual_catalogue.2.2.2.2.1,
    Source.outputLexicalSpecTokens_correct, current_names,
    Source.procedureBindingsSpecTokens_correct, ProcedureBindings.SourceChecks.checked_source⟩

structure Trial : Prop where
  unchanged : Common
  profile : Source.lex Source.trialProfile = some Source.trialProfileTokens
  insertion : Source.trialProfileTokens =
    Source.specTokens.take 14 ++ expectedTokens "Fixture_Max_Length : constant Positive := 4_265;" ++
      Source.specTokens.drop 14
  profileLimit : Source.declaration "max_source_length" Source.trialProfileTokens =
    some ["constant", "positive", ":=", "4_096"]
  trialLimit : Source.declaration "fixture_max_length" Source.trialProfileTokens =
    some ["constant", "positive", ":=", "4_265"]
  lexical : Source.lex Source.trialLexical = some Source.trialLexicalTokens
  names : NameChecks Source.trialLexicalTokens "fixture_max_length"
  bindings : Source.lex Source.trialBindings = some Source.trialBindingsTokens
  checked : ProcedureBindings.TrialChecks.CheckedSource

theorem trial : Trial :=
  ⟨common, Source.trialProfileTokens_correct, by decide +kernel, by decide +kernel, by decide +kernel,
    Source.trialLexicalTokens_correct, trial_names, Source.trialBindingsTokens_correct,
    ProcedureBindings.TrialChecks.checked_source⟩

/-- Distinct caller obligation, outside the two name expressions. A production
    lexical refinement expecting Capacity_Value cannot be specialized as is. -/
theorem literal_result_changed :
    functionHeader "literal_length" "is" Source.outputLexicalSpecTokens =
      some (expectedTokens "(Text : String; Position : Cursor) return Capacity_Value") ∧
    functionHeader "literal_length" "is" Source.trialLexicalTokens =
      some (expectedTokens "(Text : String; Position : Cursor) return Natural") ∧
    functionHeader "literal_length" "is" Source.trialLexicalTokens ≠
      functionHeader "literal_length" "is" Source.outputLexicalSpecTokens := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem both :
    (Production ∧ ∀ calls names, Interpreted 4096 calls names → Correct 4096 calls) ∧
    (Trial ∧ ∀ calls names, Interpreted 4265 calls names → Correct 4265 calls) :=
  ⟨⟨production, fun _ _ h => complete h⟩, ⟨trial, fun _ _ h => complete h⟩⟩

end Silver.PositionSources
