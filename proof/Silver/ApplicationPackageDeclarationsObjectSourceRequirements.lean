module

public import Silver.ScalarInitializerPackageObjectSource
public import Silver.ScalarOutputReaderSource

@[expose] public section

namespace Silver.ApplicationPackageDeclarations.ObjectSourceChecks
open SourceBridge ScalarFunctions.Initializers

abbrev ordinaryFunction := Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction
abbrev objectHeader := PackageObjectNative.headerTokens

def constraintRecord := expectedTokens "record After : Literal_Position; Bounds : Scalars.Interval; end record"
def staticRecord := expectedTokens "record After : Literal_Position := 0; Value : Boolean := False; end record"
def scalarRecord := expectedTokens "record After : Literal_Position; Bounds : Silver_Scalars.Interval; Operands : Operand_Count; Static : Boolean; Reads : Read_Effect; end record"

def integerDeclaration : List String :=
  ScalarExpression.Native.OutputReader.Helper.expression.header ++
  expectedTokens "with Global => null, Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then" ++
  expectedTokens "Position <= Text'Last + 1 and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog) and then" ++
  expectedTokens "Scalar_Expressions.Valid_Environment (Text, Names) and then Valid_Name_State (Text, Mask_First, Mask_After) and" ++
  expectedTokens "then Silver_Array_Bindings.Valid_Metadata (Text, Arrays), Static => Same_Read_Tables (Exec_Context, Catalog," ++
  expectedTokens "Names, Arrays, Elaborating, Declaration_Count)), Post => (Runtime => Read_Integer_Expression'Result.After = 0 or" ++
  expectedTokens "else (Read_Integer_Expression'Result.After in Position + 1 .. Text'Last + 1 and then" ++
  expectedTokens "Read_Integer_Expression'Result.Operands > 0), Static => Valid_Result_Reads (Catalog, Watch," ++
  expectedTokens "Read_Integer_Expression'Result.After, Read_Integer_Expression'Result.Reads)), Subprogram_Variant => (Decreases =>" ++
  expectedTokens "(Text'Last + 1) - Position, Decreases => 20)"

/-- Each stage consumes its predecessor's typed frame. The same tree renders
Package_Object_At and executes its rejection and return paths with the original
Local and Catalog arguments. The global Integer branch omits the remaining
arguments of Output_Profile.Read_Integer_Expression. -/
structure Checked (profile scalarSpec : List String) : Prop where
  object : PackageObjectNative.Checked profile
  stages : ∀ calls text frame info localObject catalog protectedComponent,
    PackageObjectNative.run calls text frame info localObject catalog protectedComponent =
      ((PackageObjectNative.parsed calls (PackageObjectNative.initial calls text frame info localObject catalog protectedComponent)).map
        (PackageObjectNative.finish calls)).getD {}
  constraintType : Silver.Lexical.SourceBridge.recordDeclaration "scalar_constraint_result" profile = some constraintRecord
  staticType : Silver.Lexical.SourceBridge.recordDeclaration "static_boolean_result" profile = some staticRecord
  scalarType : Silver.Lexical.SourceBridge.recordDeclaration "expression_result" scalarSpec = some scalarRecord
  scalarDeclaration : functionHeader "read_integer_expression" ";" profile = some integerDeclaration
  scalarSpecialization : functionHeader "read_integer_expression" "is" profile =
    some ScalarExpression.Native.OutputReader.Helper.expression.header

end Silver.ApplicationPackageDeclarations.ObjectSourceChecks
