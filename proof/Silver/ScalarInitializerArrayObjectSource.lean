module

public import Silver.ComposeArrayDeclarationSource
public import Silver.ScalarInitializerArrayValueContracts
public import Silver.ScalarInitializerPhysicalArrayObject

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ArrayObjectSource
open Compose SourceBridge

/-- Carry the new fields and actuals through the inherited, precedence- and
scope-checked declaration expressions. Each alternative consumes the complete
changed end of the old constructor. Selection compares the entire output
body, including surrounding guards, named associations and ghost commands. -/
def route : List String → List String
  | "true" :: ")" :: "else" :: "scalar_expressions" :: "." :: "read_expression" :: "(" :: rest =>
    expectedTokens "True, Scalar_Expressions.No_Reads) else Read_Integer_Expression (" ++ route rest
  | "scalar_expressions" :: "." :: "read_expression" :: "(" :: rest =>
    ["read_integer_expression", "("] ++ route rest
  | "0" :: "," :: "first" :: "," :: "after" :: ")" :: rest =>
    expectedTokens "0, First, After, Catalog)" ++ route rest
  | "0" :: "," :: "type_mark" :: "." :: "bounds" :: ")" :: rest =>
    expectedTokens "0, Type_Mark.Bounds, First, After, Catalog)" ++ route rest
  | "array_declaration_model" :: "(" :: "text" :: "," :: "state" :: "," :: "arguments" :: ")" :: rest =>
    expectedTokens "Array_Declaration_Model (Text, State, Arguments, Catalog)" ++ route rest
  | t :: ts => t :: route ts
  | [] => []

def model := route (Compose.Expressions.arrayDeclarationBody false).render
def executable := route ArrayDeclarationNative.rendered

def signature := expectedTokens "(Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State"

def inputs := expectedTokens "Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog) and then Valid_State (Text, State)"

def validResult (name : String) := expectedTokens ("Valid_State (Text, " ++ name ++ "'Result) and then (" ++ name ++
  "'Result.Position = 0 or else " ++ name ++ "'Result.Position > State.Position)")

def modelContract := signature ++ expectedTokens "with Ghost => Static, Global => null, Pre =>" ++ inputs ++
  expectedTokens ", Post =>" ++ validResult "Array_Declaration_Model"

def executableContract := signature ++ expectedTokens "with Global => null, Pre =>" ++ inputs ++
  expectedTokens ", Post => (Runtime =>" ++ validResult "Array_Declaration_At" ++
  expectedTokens ", Static => Array_Declaration_At'Result = Array_Declaration_Model (Text, State, Arguments, Catalog))"

structure Checked (tokens : List String) : Prop where
  modelHeader : functionHeader "array_declaration_model" "is" tokens = some signature
  modelSpec : functionHeader "array_declaration_model" ";" tokens = some modelContract
  modelBody : expressionDeclaration "array_declaration_model" tokens = some (model, [])
  executableHeader : functionHeader "array_declaration_at" "is" tokens = some signature
  executableSpec : functionHeader "array_declaration_at" ";" tokens = some executableContract
  executableBody : BooleanDeclarationNative.SourceChecks.ordinaryFunction "array_declaration_at" tokens = some executable
  equality : procedureHeader "lemma_parser_state_equality" "is" tokens = some (expectedTokens
    "(Left, Right : Parser_State) with Ghost => Static, Global => null, Pre => Same_Parser_State (Left, Right), Post => Left = Right and then Same_Parser_State (Left, Right)")

/-- Both named bound aggregates supply all five fields. The anonymous branches
and one-element association pass the original pool, including interval cells. -/
def namedBound (following : Nat) (bound : Int) : ScalarExpression.Native.FullResult :=
  ⟨⟨following, .singleton bound, 1, true⟩, ScalarReadEffects.noReads⟩

theorem named_lower (text : Source) (s : ParserState) (read : PhysicalArrayHeaders.Reader)
    (named : PhysicalArrayHeaders.named text s ≠ 0) :
    (namedBound (Compose.nameAfter text (skipAt text (PhysicalArrayHeaders.start text s)))
      (ArrayBindings.arrayType s.arrayNames.types (PhysicalArrayHeaders.named text s)).bounds.lower).toResult =
      PhysicalArrayHeaders.lower text s read := by
  simp only [PhysicalArrayHeaders.lower, ite_eq_left named, namedBound]

theorem named_upper (text : Source) (s : ParserState) (read : PhysicalArrayHeaders.Reader) (low : ScalarExpression.Result)
    (named : PhysicalArrayHeaders.named text s ≠ 0) :
    (namedBound (Compose.nameAfter text (skipAt text (PhysicalArrayHeaders.start text s)))
      (ArrayBindings.arrayType s.arrayNames.types (PhysicalArrayHeaders.named text s)).bounds.upper).toResult =
      PhysicalArrayHeaders.upper text s read low := by
  simp only [PhysicalArrayHeaders.upper, ite_eq_left named, namedBound]

end Silver.ScalarFunctions.Initializers.ArrayObjectSource
