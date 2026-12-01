module

public import Silver.ScalarControlOrdinaryNative
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate BodyNative SourceBridge

def signature (withStop : Bool) : List String :=
  expectedTokens "(Text : String; Context : Body_Context; Scan : Body_Scan;" ++
    (if withStop then expectedTokens "Stop : Body_Stop;" else []) ++
    expectedTokens "Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Body_Scan"

def precondition : List String :=
  expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
    expectedTokens "and then Valid_Function_Catalog (Text, Catalog) and then Procedures.Valid_Metadata (Text, Procedure_Catalog)" ++
    expectedTokens "and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan),"

def progress (name operator : String) : List String :=
  expectedTokens "Valid_Body (Text, Context," ++ [name] ++ expectedTokens "'Result) and then (" ++
    [name] ++ expectedTokens "'Result.Position = 0 or else" ++ [name] ++
    expectedTokens "'Result.Position" ++ [operator] ++ expectedTokens "Scan.Position)"

def rank (n : String) : List String :=
  expectedTokens ", Subprogram_Variant => (Decreases => (Text'Last + 1) - Scan.Position, Decreases =>" ++ [n, ")"]

def scannerSpec (name operator n : String) : List String :=
  signature false ++ expectedTokens "with Global => null," ++ precondition ++ expectedTokens "Post =>" ++
    progress name operator ++ rank n

def tailModelSpec : List String :=
  signature true ++ expectedTokens "with Ghost => Static, Global => null," ++ precondition ++
    expectedTokens "Post =>" ++ progress "body_tail_model" ">=" ++ rank "3"

def tailSpec : List String :=
  signature true ++ expectedTokens "with Global => null," ++ precondition ++
    expectedTokens "Post => (Runtime =>" ++ progress "body_tail" ">=" ++
    expectedTokens ", Static => Body_Tail'Result =" ++ (ScanExpr.tailModel .current .input).render ++ [")"] ++ rank "4"

def readSpec : List String :=
  signature true ++ expectedTokens "with Global => null," ++ precondition ++
    expectedTokens "Post => (Runtime =>" ++ progress "read_body" ">" ++
    expectedTokens ", Static => Read_Body'Result =" ++ readContractBody.render ++ [")"] ++ rank "3"

/-- Body_Tail's discharged Static postcondition relates the executable
wrapper to the recursive original. The new catalogue type and every scalar
fact or effect of that complete scan participate in the equality. -/
structure Checked (tokens : List String) : Prop where
  statementSpec : functionHeader "statement_body" ";" tokens = some (scannerSpec "statement_body" ">" "2")
  statementSignature : functionHeader "statement_body" "is" tokens = some (signature false)
  statementBody : Source.expressionBody "statement_body" tokens = some dispatch.render
  loopSpec : functionHeader "loop_body" ";" tokens = some (scannerSpec "loop_body" ">" "1")
  loopSignature : functionHeader "loop_body" "is" tokens = some (signature false)
  conditionalSpec : functionHeader "conditional_body" ";" tokens = some (scannerSpec "conditional_body" ">" "1")
  conditionalSignature : functionHeader "conditional_body" "is" tokens = some (signature false)
  conditional : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "conditional_body" tokens =
    some (functionTokens conditionalFunction "conditional_body")
  alternativeSpec : functionHeader "alternative_body" ";" tokens = some (scannerSpec "alternative_body" ">=" "1")
  alternativeSignature : functionHeader "alternative_body" "is" tokens = some (signature false)
  alternative : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "alternative_body" tokens =
    some (functionTokens alternativeFunction "alternative_body")
  modelContract : functionHeader "body_tail_model" ";" tokens = some tailModelSpec
  modelSignature : functionHeader "body_tail_model" "is" tokens = some (signature true)
  modelBody : Source.expressionBody "body_tail_model" tokens = some tailModelBody.render
  tailContract : functionHeader "body_tail" ";" tokens = some tailSpec
  tailSignature : functionHeader "body_tail" "is" tokens = some (signature true)
  readContract : functionHeader "read_body" ";" tokens = some readSpec
  readSignature : functionHeader "read_body" "is" tokens = some (signature true)
  readBody : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_body" tokens =
    some (functionTokens readFunction "read_body")

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
