module

public import Silver.ScalarExpressionFullPrimitiveSource
public import Silver.ScalarArrayAttributeFullNative
public import Silver.ScalarArrayAttributeSource
public import Silver.ScalarEnvironmentSourceBridge
public import Silver.ScalarReferenceSourceChecks
public import Silver.ScalarPrecedenceOpeningSource
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarExpression.PackageSource
open Silver.SourceBridge Silver.Lexical.SourceBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def arraySignature := expectedTokens "(Text : String; Position : Literal_Position; Names : Environment; Arrays : Silver_Array_Bindings.Metadata; Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0; Range_Query : Boolean := False) return Expression_Result"
def arrayContract := expectedTokens "(Text : String; Position : Literal_Position; Names : Environment; Arrays : Silver_Array_Bindings.Metadata; Mask_First : Literal_Position := 0; Mask_After : Literal_Position := 0; Range_Query : Boolean := False) return Expression_Result with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Environment (Text, Names) and then Valid_Name_State (Text, Mask_First, Mask_After) and then Silver_Array_Bindings.Valid_Metadata (Text, Arrays), Post => (Runtime => Read_Array_Attribute'Result.After = 0 or else (Read_Array_Attribute'Result.After in Position + 1 .. Text'Last + 1 and then not Silver_Scalars.Is_Empty (Read_Array_Attribute'Result.Bounds) and then Read_Array_Attribute'Result.Operands = 1 and then Read_Array_Attribute'Result.Static), Static => (if Read_Array_Attribute'Result.After = 0 then Read_Array_Attribute'Result = Invalid else Read_Array_Attribute'Result.Reads = No_Reads))"

abbrev Declarations (spec : List String) : Prop :=
  typeDeclaration "array_read_mode" spec =
    some (expectedTokens "(All_Elements, Mutable_Elements, No_Elements)") ∧
  Source.declaration "max_bindings" spec =
    some (expectedTokens "constant Positive := Max_Source_Length / 7") ∧
  Source.declaration "max_operands" spec =
    some (expectedTokens "constant Positive := 64") ∧
  subtypeDeclaration "binding_count" spec =
    some (expectedTokens "Natural range 0 .. Max_Bindings") ∧
  subtypeDeclaration "binding_index" spec =
    some (expectedTokens "Positive range 1 .. Max_Bindings") ∧
  subtypeDeclaration "operand_count" spec =
    some (expectedTokens "Natural range 0 .. Max_Operands") ∧
  recordDeclaration "binding" spec =
    some (expectedTokens "record First, After : Literal_Position; Bounds : Silver_Scalars.Interval; Static : Boolean; Declared_Bounds : Silver_Scalars.Interval; Mutable : Boolean; Qualifier_First, Qualifier_After : Literal_Position := 0; end record") ∧
  typeDeclaration "binding_array" spec =
    some (expectedTokens "array (Binding_Index) of Binding") ∧
  recordDeclaration "environment" spec =
    some (expectedTokens "record Count : Binding_Count; Items : Binding_Array; end record") ∧
  recordDeclaration "expression_result" spec =
    some (expectedTokens "record After : Literal_Position; Bounds : Silver_Scalars.Interval; Operands : Operand_Count; Static : Boolean; Reads : Read_Effect; end record") ∧
  Source.declaration "empty_binding" spec =
    some (expectedTokens "constant Binding := (0, 0, Silver_Scalars.Empty, False, Silver_Scalars.Empty, False, 0, 0)") ∧
  Source.declaration "empty_environment" spec =
    some (expectedTokens "constant Environment := (0, (others => Empty_Binding))") ∧
  Source.declaration "invalid" spec =
    some (expectedTokens "constant Expression_Result := (0, Silver_Scalars.Empty, 0, False, No_Reads)") ∧
  Source.expressionBody "valid_environment" spec =
    some (expectedTokens "for all Index in 1 .. Names.Count => Names.Items (Index).First > 0 and then Valid_Name_State (Text, Names.Items (Index).First, Names.Items (Index).After) and then Valid_Name_State (Text, Names.Items (Index).Qualifier_First, Names.Items (Index).Qualifier_After)")


abbrev Headers (spec body : List String) : Prop :=
  functionHeader "valid_environment" ";" spec =
    some ["(", "text", ":", "string", ";", "names", ":", "environment", ")", "return", "boolean", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length"] ∧
  functionHeader "valid_environment" "is" spec =
    some ["(", "text", ":", "string", ";", "names", ":", "environment", ")", "return", "boolean"] ∧
  functionHeader "lookup_model" ";" spec =
    some ["(", "text", ":", "string", ";", "names", ":", "environment", ";", "first", ",", "after", ":", "literal_position", ";", "index", ":", "binding_count", ";", "qualifier_first", ":", "literal_position", ":=", "0", ";", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "binding_count", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_environment", "(", "text", ",", "names", ")", "and", "then", "index", "<=", "names", ".", "count", "and", "then", "first", "<=", "text", "'", "last", "+", "1", "and", "then", "after", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_name_state", "(", "text", ",", "qualifier_first", ",", "qualifier_after", ")", ",", "post", "=>", "lookup_model", "'", "result", "<=", "index", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "index", ")"] ∧
  functionHeader "lookup" ";" spec =
    some ["(", "text", ":", "string", ";", "names", ":", "environment", ";", "first", ",", "after", ":", "literal_position", ";", "qualifier_first", ":", "literal_position", ":=", "0", ";", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "binding_count", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_environment", "(", "text", ",", "names", ")", "and", "then", "first", "<=", "text", "'", "last", "+", "1", "and", "then", "after", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_name_state", "(", "text", ",", "qualifier_first", ",", "qualifier_after", ")", ",", "post", "=>", "(", "runtime", "=>", "lookup", "'", "result", "<=", "names", ".", "count", ",", "static", "=>", "lookup", "'", "result", "=", "lookup_model", "(", "text", ",", "names", ",", "first", ",", "after", ",", "names", ".", "count", ",", "qualifier_first", ",", "qualifier_after", ")", ")"] ∧
  functionHeader "append" "is" spec =
    some ["(", "names", ":", "environment", ";", "item", ":", "binding", ")", "return", "environment"] ∧
  functionHeader "lookup_model" "is" body =
    some ["(", "text", ":", "string", ";", "names", ":", "environment", ";", "first", ",", "after", ":", "literal_position", ";", "index", ":", "binding_count", ";", "qualifier_first", ":", "literal_position", ":=", "0", ";", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "binding_count"] ∧
  functionHeader "lookup" "is" body =
    some ["(", "text", ":", "string", ";", "names", ":", "environment", ";", "first", ",", "after", ":", "literal_position", ";", "qualifier_first", ":", "literal_position", ":=", "0", ";", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "binding_count"] ∧
  functionHeader "skip" ";" body =
    some ["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "runtime", "=>", "(", "if", "position", "=", "0", "then", "skip", "'", "result", "=", "0", "else", "skip", "'", "result", "in", "position", "..", "text", "'", "last", "+", "1", ")", ",", "static", "=>", "skip", "'", "result", "=", "(", "if", "position", "=", "0", "then", "0", "else", "trivia_end", "(", "text", ",", "position", ")", ")", ")"] ∧
  functionHeader "skip" "is" body =
    some ["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position"] ∧
  functionHeader "symbol" ";" body =
    some ["(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "item", ":", "character", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "symbol", "'", "result", "=", "0", "or", "else", "symbol", "'", "result", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1"] ∧
  functionHeader "symbol" "is" body =
    some ["(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "item", ":", "character", ")", "return", "literal_position"] ∧
  functionHeader "name_after" ";" body =
    some ["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "runtime", "=>", "name_after", "'", "result", "=", "0", "or", "else", "name_after", "'", "result", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ",", "static", "=>", "name_after", "'", "result", "=", "(", "if", "position", "=", "0", "then", "0", "else", "identifier_end", "(", "text", ",", "position", ")", ")", ")"] ∧
  functionHeader "name_after" "is" body =
    some ["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position"]

/-- The current scalar package retains its exact five-field result, primitive
expression bodies, full shape-query implementation and lexical/environment
helpers. The relocated output-profile expression readers are checked separately. -/
structure Checked (spec body : List String) : Prop where
  declarations : Declarations spec
  headers : Headers spec body
  primitives : Native.FullPrimitiveSource.Checked spec body
  environment : EnvironmentSourceBridge.Checked spec
  reference : ReferenceSourceChecks.Checked spec body
  openings : Native.OpeningSource.Checked spec body
  arraySpec : functionHeader "read_array_attribute" ";" spec = some arrayContract
  arrayHeader : functionHeader "read_array_attribute" "is" body = some arraySignature
  arrayBody : SourceChecks.imperativeFunctionBody "read_array_attribute" body =
    some Native.fullArrayAttributeBody.render
  arrayPrecedence : Native.fullArrayAttributeBody.wellFormed = true
  arrayScope : Native.fullArrayAttributeBody.scoped Native.arrayAttributeScope = true
  lookupBody : Source.expressionBody "lookup_model" body = some Native.lookupBody.render
  lookupPrecedence : Native.lookupBody.wellFormed = true
  symbolBody : Source.expressionBody "symbol" body = some Native.symbolBody.render
  symbolPrecedence : Native.symbolBody.wellFormed = true
  bodyEnvironment : Source.expressionBody "body_environment" body = some (expectedTokens
    "Count => Names.Count, Items => (for Index in Binding_Index => Body_Binding (Names.Items (Index)))")

theorem actual_checked : Checked Source.scalarExpressionSpecTokens Source.scalarExpressionBodyTokens := by
  constructor
  · decide +kernel
  · unfold Headers; repeat' apply And.intro; all_goals decide +kernel
  · exact Native.FullPrimitiveSource.actual_checked
  · exact EnvironmentSourceBridge.actual_source_checked
  · exact ReferenceSourceChecks.actual_reference
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Native.fullArrayAttributeBody, Native.Imperative.Body.render,
      Native.fullGuard, Native.Imperative.Command.list, List.foldr_cons, List.foldr_nil,
      Native.Imperative.Command.render, Native.Imperative.Command.renderElse]
    decide +kernel
  all_goals decide +kernel

end Silver.ScalarExpression.PackageSource
