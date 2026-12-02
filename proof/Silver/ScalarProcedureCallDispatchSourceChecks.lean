module

public import Silver.PredicateProcedureCallWholeSourceParts.BodyEquality
public import Silver.ProcedureNameSourceChecks
public import Silver.ScalarProcedureCallNativeDispatch
import all Init.Data.Repr

@[expose] public section

namespace Silver.PredicateProcedureCallSourceChecks
open ScalarFunctions.Occurrence.Mixed SourceBridge

/-- The current local and package procedure paths share the native argument
reader, target identity and separation check. Runtime selection retains the
original metadata and the complete input and output flow of Procedure_Call. -/
structure CurrentChecked (tokens : List String) : Prop where
  origin : typeDeclaration "procedure_origin" tokens =
    some (expectedTokens "(No_Procedure, Local_Procedure, Library_Procedure)")
  variant : Lexical.SourceBridge.discriminatedRecordDeclaration "procedure_head" tokens = some (expectedTokens
    "(Origin : Procedure_Origin := No_Procedure) is record After : Literal_Position; case Origin is when No_Procedure => null; when Local_Procedure => Local_Id : Procedures.Procedure_Index; when Library_Procedure => Library_Id : Packages.Routine_Index; end case; end record")
  absent : Source.declaration "no_procedure_head" tokens = some (expectedTokens "constant Procedure_Head := (No_Procedure, 0)")
  head : ProcedureCallNative.HeadChecked tokens
  formals : ProcedureCallNative.FormalsChecked tokens
  payload : ProcedureCallNative.PayloadChecked tokens
  aliases : ProcedureNameSourceChecks.CheckedSource tokens
  bodyEquality : Predicate.ProcedureCallNative.BodyEquality.Checked tokens
  call : ProcedureCallNative.CallChecked tokens

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem checked_current : CurrentChecked Source.outputBodyTokens where
  origin := by decide +kernel
  variant := by decide +kernel
  absent := by decide +kernel
  head := by constructor <;> decide +kernel
  formals := by constructor <;> decide +kernel
  payload := by constructor <;> decide +kernel
  aliases := ProcedureNameSourceChecks.checked_source
  bodyEquality := PredicateProcedureCallWholeSourceCandidate.Parts.bodyEquality
  call := by constructor <;> decide +kernel

end Silver.PredicateProcedureCallSourceChecks
