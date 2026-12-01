module

public import Silver.ScalarInitializerClosedPhysical

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical.Source
open SourceBridge

def signature : List String := expectedTokens
  "(Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State"

def pre : List String := expectedTokens
  "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog) and then Valid_State (Text, State)"

def preserve : List String := ["functions", "procedures", "first_procedure_parameter", "first_parameter", "pure"]

def resultTokens (name : String) : List String := [name, "'", "result"]

def post (name comparison : String) : List String :=
  let result := resultTokens name
  expectedTokens "Valid_State (Text," ++ result ++ expectedTokens ") and then (" ++ result ++
    expectedTokens ".Position = 0 or else (" ++ result ++ [".", "position", comparison] ++ expectedTokens "State.Position" ++
    preserve.flatMap (fun field => expectedTokens "and then" ++ result ++ [".", field, "=", "state", ".", field]) ++ [")", ")"]

def localBody : List String :=
  expectedTokens "declare Scalar : constant Parser_State := Scalar_Declaration_At (Text, State, Arguments, Catalog);" ++
  expectedTokens "Flag : constant Parser_State := Boolean_Declaration_At (Text, State, Arguments, Catalog); begin (if Scalar.Position /= 0 then Scalar else Flag)"

def modelBody : List String :=
  expectedTokens "if State.Position = 0 then Invalid_State elsif Take_Token (Text, State.Position, Begin_Keyword) /= 0 then State" ++
  expectedTokens "else (declare Next : constant Parser_State := Function_Local_At (Text, State, Arguments, Catalog);" ++
  expectedTokens "begin (if Next.Position = 0 then Invalid_State else Function_Locals_Model (Text, Next, Arguments, Catalog)))"

def loopBody : List String :=
  expectedTokens "Current : Parser_State := State; begin while Current.Position /= 0 loop" ++
  expectedTokens "pragma Loop_Invariant (Valid_State (Text, Current)); pragma Loop_Invariant (Current.Position >= State.Position);" ++
  preserve.flatMap (fun field => expectedTokens "pragma Loop_Invariant (Current." ++ [field, "=", "state", ".", field, ")", ";"]) ++
  expectedTokens "pragma Loop_Invariant (Static => Function_Locals_Model (Text, State, Arguments, Catalog) = Function_Locals_Model (Text, Current, Arguments, Catalog));" ++
  expectedTokens "pragma Loop_Variant (Increases => Current.Position); if Take_Token (Text, Current.Position, Begin_Keyword) /= 0 then return Current; end if;" ++
  expectedTokens "Current := Function_Local_At (Text, Current, Arguments, Catalog); end loop; return Invalid_State; end Function_Locals;"

/-- The two source loops share the order and catalogue of the physical step.
The contract of the command identifies its result with the recursive model. -/
structure Checked (tokens : List String) : Prop where
  localSpec : functionHeader "function_local_at" ";" tokens = some (signature ++ expectedTokens "with Global => null," ++ pre ++
    expectedTokens ", Post =>" ++ post "function_local_at" ">")
  modelSpec : functionHeader "function_locals_model" ";" tokens = some (signature ++ expectedTokens "with Ghost => Static, Global => null," ++ pre ++
    expectedTokens ", Post =>" ++ post "function_locals_model" ">=" ++
    expectedTokens ", Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position)")
  loopSpec : functionHeader "function_locals" ";" tokens = some (signature ++ expectedTokens "with Global => null," ++ pre ++
    expectedTokens ", Post => (Runtime =>" ++ post "function_locals" ">=" ++
    expectedTokens ", Static => Function_Locals'Result = Function_Locals_Model (Text, State, Arguments, Catalog))")
  localHeader : functionHeader "function_local_at" "is" tokens = some signature
  modelHeader : functionHeader "function_locals_model" "is" tokens = some signature
  loopHeader : functionHeader "function_locals" "is" tokens = some signature
  localResult : Silver.Source.expressionBody "function_local_at" tokens = some localBody
  modelResult : Silver.Source.expressionBody "function_locals_model" tokens = some modelBody
  loop : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "function_locals" tokens = some loopBody

end Silver.ScalarFunctions.Initializers.ClosedPhysical.Source
