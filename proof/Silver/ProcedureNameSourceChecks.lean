module

public import Silver.OutputBodyCertificate
public import Silver.ScalarProcedureCallNativePayload
import all Init.Data.Repr

@[expose] public section

namespace Silver.ProcedureNameSourceChecks
open ScalarFunctions.Occurrence.Mixed.ProcedureCallNative SourceBridge

/-- The original caller checks sibling aliasing from writable identities and
the complete physical read effect of its input reader. -/
structure CheckedSource (tokens : List String) : Prop where
  identity : IdentityChecked tokens
  sibling : SiblingChecked tokens
  watch : Lexical.SourceBridge.subtypeDeclaration "watched_object" tokens =
    some (expectedTokens "Scalar_Expressions.Watched_Object")
  noWatch : Source.declaration "no_watched_object" tokens =
    some (expectedTokens "Watched_Object renames Scalar_Expressions.No_Watched_Object")
  actual : Lexical.SourceBridge.recordDeclaration "checked_actual" tokens = some (expectedTokens
    "record First, After : Literal_Position := 0; Target : Procedure_Actual_Result := Invalid_Procedure_Actual; Object : Watched_Object := No_Watched_Object; State : Packages.State_Id := 0; Reads : Packages.State_Set := Packages.Empty_State_Set; end record")
  actuals : typeDeclaration "checked_actuals" tokens =
    some (expectedTokens "array (Procedures.Formal_Index range <>) of Checked_Actual")

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem checked_source : CheckedSource Source.outputBodyTokens where
  identity := by constructor <;> decide +kernel
  sibling := by constructor <;> decide +kernel
  watch := by decide +kernel
  noWatch := by decide +kernel
  actual := by decide +kernel
  actuals := by decide +kernel

end Silver.ProcedureNameSourceChecks
