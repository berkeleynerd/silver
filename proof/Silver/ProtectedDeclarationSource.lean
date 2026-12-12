module

public import Silver.ProtectedDeclarationNative
public import Silver.ApplicationPackageBodiesSourceShape

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.DeclarationNative

structure Checked (tokens : List String) : Prop where
  header : SourceBridge.procedureHeader "protected_spec_at" "is" tokens = some
    (SourceBridge.expectedTokens
      "( text : string ; outer : in out parser_state ; info : in out packages . metadata ) with global => null , pre => text ' first = 1 and then text ' length in 1 .. max_source_length and then valid_state ( text , outer ) , post => info . units = info . units ' old and then valid_state ( text , outer ) and then ( outer . position = 0 or else ( outer . position > outer . position ' old and then info . protected_object /= packages . no_name and then info . protected_state_count = info . state_count and then info . state_count > 0 and then info . protected_routine_count = info . routine_count and then info . routine_count > 0 ) )")
  body : ApplicationPackageBodies.SourceChecks.ordinaryProcedure "protected_spec_at" tokens = some procedure.render

end Silver.Packages.ProtectedObjects.Specification.DeclarationNative
