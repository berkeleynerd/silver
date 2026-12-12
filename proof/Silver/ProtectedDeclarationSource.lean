module

public import Silver.ProtectedDeclarationNative
public import Silver.ApplicationPackageBodiesSourceShape

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.DeclarationNative

open SourceBridge (expectedTokens)

def renderArm (arm : LiteralArm) : List String :=
  expectedTokens "(not Hiding." ++ [if arm.trueFlag then "true_hidden" else "false_hidden"] ++
  expectedTokens "and then Take_Token (Text, First," ++ [if arm.trueToken then "true_name" else "false_name"] ++
  expectedTokens ") = Object.Init_After)"

/-- The complete helper body, including the sign and integer path. The
Boolean arms use the same flag and token choices as the executable guard. -/
def literalBody : List String :=
  expectedTokens "First : Literal_Position := Object.Init_First; begin" ++
  expectedTokens "if First = 0 or else First > Text'Last or else Object.Init_After <= First then return False;" ++
  expectedTokens "elsif Object.Mark.Kind = Functions.Boolean_Kind then return" ++
  renderArm literalArms.1 ++ ["or", "else"] ++ renderArm literalArms.2 ++
  expectedTokens "; end if; if Text (First) in '+' | '-' then First := Skip_At (Text, First + 1); end if;" ++
  expectedTokens "return Silver_Scalar_Literals.Read_Integer (Text, First).After = Object.Init_After; end Component_Literal;"

structure Checked (tokens : List String) : Prop where
  literalHeader : SourceBridge.functionHeader "component_literal" "is" tokens = some (expectedTokens
    "(Text : String; Hiding : Hidden_Marks; Object : Package_Object_Result) return Boolean with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Object.Init_First <= Text'Last + 1")
  literal : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "component_literal" tokens = some literalBody
  header : SourceBridge.procedureHeader "protected_spec_at" "is" tokens = some
    (SourceBridge.expectedTokens
      "( text : string ; outer : in out parser_state ; info : in out packages . metadata ) with global => null , pre => text ' first = 1 and then text ' length in 1 .. max_source_length and then valid_state ( text , outer ) , post => info . units = info . units ' old and then valid_state ( text , outer ) and then ( outer . position = 0 or else ( outer . position > outer . position ' old and then info . protected_object /= packages . no_name and then info . protected_state_count = info . state_count and then info . state_count > 0 and then info . protected_routine_count = info . routine_count and then info . routine_count > 0 ) )")
  body : ApplicationPackageBodies.SourceChecks.ordinaryProcedure "protected_spec_at" tokens = some procedure.render

end Silver.Packages.ProtectedObjects.Specification.DeclarationNative
