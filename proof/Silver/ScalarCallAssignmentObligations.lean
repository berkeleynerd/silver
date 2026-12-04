module

public import Silver.ScalarCallAssignmentExecution
public import Silver.ScalarCallExpressionObligations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Assignments
open Predicate PackageBindings ApplicationPackageBodies.Basic

/-- Every expression node is checked on its reached flow. The final conversion
uses the destination selected at the original assignment position. -/
def Rhs.obligations (rhs : Rhs) (caller : Caller) (bodies : Bodies) (flow : Flow)
    (target : Target) : List Obligation :=
  let entries := rhs.expression.nested
  let checker := checkAt (expressionActualOps caller) entries bodies
  let calls := expressionCallObligations caller entries bodies
  let evaluation := match rhs with
    | .integer v => v.original.value.term.obligations checker calls flow
    | .boolean v => v.original.value.term.obligations caller checker calls flow
  evaluation ++ targetObligations rhs.domain target

theorem At.obligations_discharge {file ctx r model bodies scan rhs} (source : At file ctx r model bodies scan rhs)
    (valid : r.Valid ctx model bodies) (start : file.first ≤ scalarAssignmentStart file.prefixBytes scan)
    (bound : scalarAssignmentStart file.prefixBytes scan ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount scan.facts)
    (within : scan.facts.path.Bounded) (base : ScalarMetadata.BaseReady ctx.scalarNames ctx.declarationCount)
    (flags : ctx.booleanNames.length ≤ BooleanBindings.maxBindings) (bodyMode : ctx.elaborating = false)
    (accepted : (rhs.scan file.prefixBytes ctx scan).position ≠ 0) :
    discharged (rhs.obligations (callerAt ctx) bodies (model scan.facts)
      (functionAssignmentTarget file.prefixBytes ctx scan)) = true := by
  have prior := source.projected_call ▸ accepted
  obtain ⟨_, typed, _⟩ := assignment_result_checks (text := file.prefixBytes) base flags compatible.count bodyMode prior
  rw [Rhs.callResult_domain] at typed
  obtain ⟨_, checked⟩ := source.source_and_check valid start bound compatible within
  unfold Rhs.obligations
  rw [discharged_append, target_obligations_discharge typed, Bool.and_true]
  cases rhs with
  | integer value => exact integer_expression_obligations checked
  | boolean value => exact boolean_expression_obligations checked

end Silver.ScalarFunctions.Occurrence.Mixed.Assignments
