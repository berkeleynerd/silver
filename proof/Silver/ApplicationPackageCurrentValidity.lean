module

public import Silver.ApplicationPackageValiditySourceChecks
public import Silver.ScalarControlApplicationStatement

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate

private theorem valid_cell_eq (context : ParseContext) (facts : ActiveFlow) (offset : Nat) :
    ControlNative.Application.validCell context facts offset =
      ApplicationPackageCalls.flowCellCheck context facts (offset + 1) := by
  simp only [ControlNative.Application.validCell, ApplicationPackageCalls.flowCellCheck,
    Nat.add_sub_cancel, ApplicationPackageCalls.includedCheck_model]

private theorem conjunctions (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] (tail : Bool) :
    (decide p && decide q && (decide r && tail)) = (decide (p ∧ q ∧ r) && tail) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [*]

/-- The guard used by the current control scanner gives the same Boolean as
the source-selected Valid_Body expression on every raw local store. -/
theorem checked_valid_body (source : ApplicationPackageCalls.ValidityNative.Checked Source.outputBodyTokens) (locals : ApplicationNative.Locals) :
    SourceBridge.expressionDeclaration "valid_body" Source.outputBodyTokens =
      some (ApplicationPackageCalls.ValidityNative.bodyExpression.render
        ApplicationPackageCalls.ValidityNative.names, []) ∧
    ApplicationPackageCalls.ValidityNative.bodyExpression.eval ApplicationPackageCalls.ValidityNative.imports locals =
      ControlNative.Application.validBody (locals .source "text") (locals .parseContext "context")
        (locals .bodyScan "scan") := by
  refine ⟨source.bodyBody, ?_⟩
  rw [ApplicationPackageCalls.ValidityNative.body_meaning]
  have cells (context : ParseContext) (facts : ActiveFlow) :
      validCell context facts = fun offset => ApplicationPackageCalls.flowCellCheck context facts (offset + 1) :=
    funext (valid_cell_eq context facts)
  simp only [validBody, ApplicationPackageCalls.bodyValidCheck, ApplicationPackageCalls.flowValidCheck, ActiveFlow.count, cells]
  exact conjunctions _ _ _ _


end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
