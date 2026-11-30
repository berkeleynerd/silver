module

public import Silver.SourceDeclarations
public import Silver.ReviewedOutputShape
import all Init.Data.Repr

@[expose] public section

/-! Complete strengthened scalar/array type headers, checked once and reused
unchanged by the complete source candidates. The matching Static consequences
are proved over the full reader domains in `NativeTypeSpanContracts`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.NativeTypeSpanSourceParts
open Silver.SourceBridge

theorem scalar_type_header :
    functionHeader "scalar_type_at" ";" Output.SourceShape.outputImplementation =
      some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "position", ":", "literal_position", ")", "return", "scalar_constraint_result", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "runtime", "=>", "scalar_type_at", "'", "result", ".", "after", "=", "0", "or", "else", "(", "scalar_type_at", "'", "result", ".", "after", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", "and", "then", "not", "scalars", ".", "is_empty", "(", "scalar_type_at", "'", "result", ".", "bounds", ")", ")", ",", "static", "=>", "(", "if", "scalar_type_at", "'", "result", ".", "after", "/=", "0", "then", "position", ">", "0", "and", "then", "skip_at", "(", "text", ",", "position", ")", "<", "scalar_type_at", "'", "result", ".", "after", ")", ")"]) := by decide +kernel

theorem array_type_header :
    functionHeader "array_type_at" ";" Output.SourceShape.outputImplementation =
      some (expectedTokens
        "(Text : String; State : Parser_State; Position : Literal_Position) return Array_Bindings.Type_Count with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_State (Text, State) and then Position <= Text'Last + 1, Post => (Runtime => Array_Type_At'Result <= State.Array_Names.Names.Types.Count, Static => (if Array_Type_At'Result /= 0 then Position > 0))") := by decide +kernel

end Silver.NativeTypeSpanSourceParts
