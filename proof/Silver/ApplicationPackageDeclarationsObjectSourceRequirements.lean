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

/-- Each stage consumes its predecessor's typed frame. The same tree renders
Package_Object_At and executes its rejection and return paths with the original
Local and Catalog arguments. The global Integer branch omits the remaining
arguments of Output_Profile.Read_Integer_Expression. -/
structure Checked (profile scalarSpec : List String) : Prop where
  object : PackageObjectNative.Checked profile
  stages : ∀ calls text frame info localObject catalog,
    PackageObjectNative.run calls text frame info localObject catalog =
      ((PackageObjectNative.parsed calls (PackageObjectNative.initial calls text frame info localObject catalog)).map
        (PackageObjectNative.finish calls)).getD {}
  constraintType : Silver.Lexical.SourceBridge.recordDeclaration "scalar_constraint_result" profile = some constraintRecord
  staticType : Silver.Lexical.SourceBridge.recordDeclaration "static_boolean_result" profile = some staticRecord
  scalarType : Silver.Lexical.SourceBridge.recordDeclaration "expression_result" scalarSpec = some scalarRecord
  scalarSpecialization : functionHeader "read_integer_expression" "is" profile =
    some ScalarExpression.Native.OutputReader.Helper.expression.header

end Silver.ApplicationPackageDeclarations.ObjectSourceChecks
