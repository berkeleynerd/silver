module

public import Silver.ProtectedBodyNative
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.BodyFrame.Native.TokenWitnesses
open SourceBridge (expectedTokens)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem fragment_8 : expectedTokens "for I in 1 .. Info.Protected_State_Count loop pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > 0); Cell := Info.States (I); if not Packages.Valid_Name (Text, Cell.Name) then Outer := Invalid_State; return; end if; Inner := Hide_Outer (Text, Inner, Info, Cell.Name); if Inner.Position = 0 then Outer := Invalid_State; return; end if; Append_Package_Formal (Inner, Cell.Name, (Cell.Type_Name, Cell.Type_Name.After, Cell.Kind, Cell.Declared_Bounds, Cell.Type_Identity), Procedures.Input_Output); if Inner.Position = 0 or else not Valid_State (Text, Inner) then Outer := Invalid_State; return; end if; end loop;" = [
  "for", "i", "in", "1", "..", "info", ".", "protected_state_count", "loop", "pragma", "loop_invariant", "(", "valid_state", "(",
  "text", ",", "inner", ")", "and", "then", "inner", ".", "position", ">", "0", ")", ";", "cell",
  ":=", "info", ".", "states", "(", "i", ")", ";", "if", "not", "packages", ".", "valid_name", "(",
  "text", ",", "cell", ".", "name", ")", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end",
  "if", ";", "inner", ":=", "hide_outer", "(", "text", ",", "inner", ",", "info", ",", "cell", ".",
  "name", ")", ";", "if", "inner", ".", "position", "=", "0", "then", "outer", ":=", "invalid_state", ";",
  "return", ";", "end", "if", ";", "append_package_formal", "(", "inner", ",", "cell", ".", "name", ",", "(",
  "cell", ".", "type_name", ",", "cell", ".", "type_name", ".", "after", ",", "cell", ".", "kind", ",",
  "cell", ".", "declared_bounds", ",", "cell", ".", "type_identity", ")", ",", "procedures", ".", "input_output", ")", ";",
  "if", "inner", ".", "position", "=", "0", "or", "else", "not", "valid_state", "(", "text", ",", "inner",
  ")", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "end", "loop", ";"
] := by decide +kernel


end Silver.Packages.ProtectedObjects.BodyFrame.Native.TokenWitnesses
