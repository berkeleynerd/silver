module

public import Silver.ScalarControlApplicationArms
public import Silver.ApplicationPackageBodiesStatementNative

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose SourceBridge ApplicationNative ApplicationPackageBodies

def ChildSite.render (site : ChildSite) : List String :=
  let (ctx, scan) := match site with
    | .arm | .alternative => ("context", "result")
    | .loop => ("inner", "inside")
  [scan, ":=", "application_tail", "(", "text", ",", ctx, ",", scan, ",",
    BodyNative.stopName site.stop, ",", "true", ",", "catalog", ",", "procedure_catalog", ")", ";"]

def Keyword.test (key : Keyword) : List String :=
  expectedTokens "Take_Token (Text, Input.Scan.Position," ++ [key.word ++ "_keyword"] ++ expectedTokens ") /= 0"

namespace Source

def retained (command : Statement.Native.C) := command.render Statement.Native.names

def header := expectedTokens "(Text : String; Context : Body_Context; Input : Application_Scan; Catalog : Function_Catalog; Procedure_Catalog : Procedures.Metadata) return Application_Scan"

def contract := header ++ expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Input.Scan)" ++
  expectedTokens "and then Valid_Function_Catalog (Text, Catalog) and then Procedures.Valid_Metadata (Text, Procedure_Catalog)," ++
  expectedTokens "Post => Application_Statement'Result.Count = Input.Count and then Application_Statement'Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls" ++
  expectedTokens "and then Valid_Body (Text, Context, Application_Statement'Result.Scan) and then (Application_Statement'Result.Scan.Position = 0 or else Application_Statement'Result.Scan.Position > Input.Scan.Position)," ++
  expectedTokens "Subprogram_Variant => (Decreases => (Text'Last + 1) - Input.Scan.Position, Decreases => 1)"

def readGuard :=
  expectedTokens "pragma Loop_Invariant (Valid_Body (Text, Context, Result.Scan)); pragma Loop_Invariant (Valid_Flow (Context, Yes));" ++
  expectedTokens "pragma Loop_Invariant (Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls); pragma Loop_Invariant (Result.Scan.Position > Input.Scan.Position); pragma Loop_Variant (Increases => Result.Scan.Position);" ++
  expectedTokens "Start := Result.Scan.Position; Read_Condition_Into (Text, Context, Start, Result.Scan.Facts, Condition, Catalog => Catalog);" ++
  expectedTokens "if Condition.After = 0 then return Invalid_Application (Input); end if; Result.Scan.Reads := Scalar_Expressions.Union_Reads (Result.Scan.Reads, Condition.Reads);" ++
  expectedTokens "Result.Scan.Position := Take_Token (Text, Condition.After, Then_Keyword); Result.Scan.Facts := Condition.When_True; if Result.Scan.Position <= Start then return Invalid_Application (Input); end if;" ++
  ChildSite.arm.render ++ expectedTokens "if Result.Scan.Position = 0 then return Invalid_Application (Input); end if;"

def conditional :=
  expectedTokens "Result.Scan.Position := Take_Token (Text, Result.Scan.Position, If_Keyword); loop" ++
  readGuard ++ retained Statement.Native.armExit ++
  expectedTokens "end loop; if Take_Token (Text, Result.Scan.Position, Else_Keyword) /= 0 then Result.Scan.Position := Take_Token (Text, Result.Scan.Position, Else_Keyword);" ++
  ChildSite.alternative.render ++ expectedTokens "end if; if Result.Scan.Position = 0 then return Invalid_Application (Input); end if;" ++
  expectedTokens "Lemma_Joined_Flow (Context, Result.Scan.Facts, Yes); Join_Into (Result.Scan.Facts, Yes);" ++ retained (Statement.Native.close "if")

def readBound (target : String) (position : List String) : List String :=
  [target] ++ expectedTokens ":= Read_Counted_Bound (Text, Context," ++ position ++
  expectedTokens ", Input.Scan.Facts, First, Last, Catalog => Catalog);"

def counted :=
  expectedTokens "Start := Take_Token (Text, Last, In_Keyword); if Take_Token (Text, Start, Reverse_Keyword) /= 0 then Start := Take_Token (Text, Start, Reverse_Keyword); end if; declare" ++
  Statement.Native.shapeDeclaration.render Statement.Native.names ++
  expectedTokens "begin if Shape.After /= 0 then Result.Scan.Position := Take_Token (Text, Shape.After, Loop_Keyword); Bounds := Shape.Bounds; Definite := True; else" ++
  readBound "low" ["start"] ++ readBound "high" (expectedTokens "Take_Token (Text, Low.After, Range_Delimiter)") ++
  expectedTokens "Result.Scan.Reads := Scalar_Expressions.Union_Reads (Result.Scan.Reads, Scalar_Expressions.Union_Reads (Low.Reads, High.Reads)); Result.Scan.Position := Take_Token (Text, High.After, Loop_Keyword);" ++
  expectedTokens "Bounds := (if Scalars.Is_Empty (Low.Bounds) or else Scalars.Is_Empty (High.Bounds) then Scalars.Empty else Scalars.Normalize ((Low.Bounds.Lower, High.Bounds.Upper)));" ++
  expectedTokens "Definite := not Scalars.Is_Empty (Low.Bounds) and then not Scalars.Is_Empty (High.Bounds) and then Low.Bounds.Upper <= High.Bounds.Lower; end if; end;"

def inner :=
  retained Statement.Native.extendInner ++ retained Statement.Native.copyCursor ++ retained Statement.Native.copyFlags ++
  expectedTokens "Inside.Allow_Procedure_Calls := Result.Allow_Procedure_Calls; Inside.Acquires_Protected := Result.Acquires_Protected; Inside.Scan.Reads := Result.Scan.Reads; Inside.Scan.Writes := Result.Scan.Writes; Inside.Scan.Direct_Uses := Result.Scan.Direct_Uses; Inside.Scan.Called_Uses := Result.Scan.Called_Uses; Inside.Scan.Output_On_Invalid := Result.Scan.Output_On_Invalid;" ++
  retained Statement.Native.prepareValues ++ retained Statement.Native.copyValues ++ retained Statement.Native.setIterator ++
  ChildSite.loop.render ++ expectedTokens "if Inside.Scan.Position = 0 then return Invalid_Application (Input); end if;" ++
  retained (Statement.Native.moveCursor Statement.Native.scan Statement.Native.insideScan) ++
  retained (Statement.Native.moveFlags Statement.Native.scan Statement.Native.insideScan) ++
  expectedTokens "Result.Scan.Reads := Inside.Scan.Reads; Result.Scan.Writes := Inside.Scan.Writes; Result.Scan.Direct_Uses := Inside.Scan.Direct_Uses; Result.Acquires_Protected := Inside.Acquires_Protected; Result.Scan.Called_Uses := Inside.Scan.Called_Uses; Result.Scan.Output_On_Invalid := Inside.Scan.Output_On_Invalid;" ++ retained Statement.Native.returnPath

/-- The package-name guard selects the library from the complete
Function_Catalog passed to this invocation. -/
def binder :=
  (Statement.Native.binderRejected.render Statement.Native.names).flatMap
    (fun token => if token = "info" then ["catalog", ".", "library_info"] else [token])

def loop :=
  expectedTokens "if Catalog.Role = Protected_Action then return Invalid_Application (Input); end if;" ++
  retained Statement.Native.forBinder ++ ["if"] ++ binder ++ expectedTokens "then return Invalid_Application (Input); end if; if Take_Token (Text, Last, Of_Keyword) /= 0 then" ++
  retained Statement.Native.arrayCommands ++ ["else"] ++ counted ++
  expectedTokens "end if; if Result.Scan.Position <= Input.Scan.Position then return Invalid_Application (Input); end if; Widen_Into (Context, Result.Scan.Facts); pragma Assert (Static => Valid_Flow (Context, Result.Scan.Facts)); declare" ++
  Statement.Native.innerDeclarations.flatMap (Declaration.render Statement.Native.names) ++ ["begin"] ++ inner ++ ["end", ";"] ++ retained (Statement.Native.close "loop")

def statement :=
  Statement.Native.declarations.flatMap (Declaration.render Statement.Native.names) ++
  expectedTokens "begin if Input.Scan.Position = 0 then return Invalid_Application (Input); end if; if" ++
  Keyword.conditional.test ++ ["then"] ++ conditional ++ ["elsif"] ++ Keyword.loop.test ++ ["then"] ++ loop ++
  expectedTokens "else return Application_Basic (Text, Context, Input, Catalog, Procedure_Catalog); end if;" ++
  expectedTokens "if Result.Scan.Position <= Input.Scan.Position or else not Valid_Body (Text, Context, Result.Scan) then return Invalid_Application (Input); end if; return Result; end Application_Statement;"

structure Checked (tokens : List String) : Prop where
  specification : functionHeader "application_statement" ";" tokens = some contract
  implementation : functionHeader "application_statement" "is" tokens = some header
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "application_statement" tokens = some statement

end Source
end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
