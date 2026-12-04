module

public import Silver.OutputBodyCertificate
public import Silver.ScalarCallFunctionBodyNative
public import Silver.ScalarCallNativeInput
public import Silver.ScalarCallOutputPrefixNative
public import Silver.ScalarCallProcedureBodyNative
public import Silver.ScalarCallRoutineReturn
public import Silver.ScalarExpressionFunctionNativeBody
public import Silver.ScalarOutputArrayAtom
public import Silver.ScalarOutputAssignmentBodies
public import Silver.ScalarOutputAtomSource
public import Silver.ScalarOutputBasicDispatch
public import Silver.ScalarOutputGroupMark
public import Silver.ScalarOutputGroupSource
public import Silver.ScalarOutputInputStep
public import Silver.ScalarOutputManyInputsCandidate
public import Silver.ScalarOutputUserCallCandidate
public import Silver.ScalarOutputSignedSource
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarExpression.Native.OutputReader

theorem GroupSource.actual_checked : GroupSource.Checked Source.outputBodyTokens where
  header := by intro helper; cases helper <;> decide +kernel
  implementation := by intro helper; cases helper <;> decide +kernel

theorem SignedSource.actual_checked : SignedSource.Checked Source.outputBodyTokens where
  signature := by decide +kernel
  body := by decide +kernel

theorem ArrayAtom.actual_checked : ArrayAtom.Checked Source.outputBodyTokens where
  signature := by decide +kernel
  body := by decide +kernel

theorem AtomSource.actual_checked : AtomSource.Checked Source.outputBodyTokens where
  signature := by decide +kernel
  body := by decide +kernel

end Silver.ScalarExpression.Native.OutputReader

namespace Silver.ScalarFunctions.ExpressionFunctions.NativeBody

theorem actual_checked : Checked Source.outputBodyTokens where
  declaration := by decide +kernel
  header := by decide +kernel
  body := by decide +kernel

end Silver.ScalarFunctions.ExpressionFunctions.NativeBody

namespace Silver.ScalarFunctions.Occurrence.Mixed

theorem GroupScan.Native.actual_checked : GroupScan.Native.Checked Source.outputBodyTokens where
  stepHeader := by decide +kernel
  stepBody := by decide +kernel
  loopHeader := by decide +kernel
  loopBody := by decide +kernel

theorem FunctionBodyNative.actual_checked : FunctionBodyNative.Checked Source.outputBodyTokens where
  declaration := by decide +kernel
  header := by decide +kernel
  body := by decide +kernel

theorem FunctionBodyNative.actual_declaration_checked : FunctionBodyNative.DeclarationChecked Source.outputBodyTokens where
  declaration := by decide +kernel
  header := by decide +kernel
  body := by decide +kernel

theorem OutputPrefix.actual_prefix_checked : OutputPrefix.PrefixChecked Source.outputBodyTokens where
  declaration := by decide +kernel
  header := by decide +kernel
  body := by decide +kernel

theorem ProcedureBodyNative.actual_checked : ProcedureBodyNative.Checked Source.outputBodyTokens where
  declaration := by decide +kernel
  header := by decide +kernel
  body := by decide +kernel

theorem ProcedureBodyNative.actual_declaration_checked : ProcedureBodyNative.DeclarationChecked Source.outputBodyTokens where
  declaration := by decide +kernel
  header := by decide +kernel
  body := by decide +kernel

theorem NativeArguments.actual_step_checked : NativeArguments.StepChecked Source.outputBodyTokens where
  signature := by decide +kernel
  body := by decide +kernel

theorem NativeArguments.actual_loop_checked : NativeArguments.LoopChecked Source.outputBodyTokens where
  markHeader := by
    refine Eq.trans ?_ NativeArguments.checkedLoopFragment.markHeader
    decide +kernel
  markBody := by
    refine Eq.trans ?_ NativeArguments.checkedLoopFragment.markBody
    decide +kernel
  signature := by
    refine Eq.trans ?_ NativeArguments.checkedLoopFragment.signature
    decide +kernel
  body := by
    refine Eq.trans ?_ NativeArguments.checkedLoopFragment.body
    decide +kernel

theorem UserCall.actual_checked : UserCall.Checked Source.outputBodyTokens where
  signature := by
    refine Eq.trans ?_ UserCall.checkFragment.signature
    decide +kernel
  body := by
    refine Eq.trans ?_ UserCall.checkFragment.body
    decide +kernel

theorem NativeInput.actual_checked : NativeInput.Checked Source.outputBodyTokens where
  signature := by decide +kernel
  body := by decide +kernel

theorem OutputPrefix.actual_checked : OutputPrefix.Checked Source.outputBodyTokens where
  signature := by decide +kernel
  body := by decide +kernel

theorem RoutineReturn.actual_checked : RoutineReturn.Checked Source.outputBodyTokens where
  resultSignature := by decide +kernel
  result := by decide +kernel
  terminal := by decide +kernel
  signature := by decide +kernel

theorem Assignments.Native.actual_checked : Assignments.Native.Checked Source.outputBodyTokens where
  signature := by intro kind; cases kind <;> decide +kernel
  body := by intro kind; cases kind <;> decide +kernel

namespace Basic
open Predicate

theorem actual_checked : Checked Source.outputBodyTokens where
  dispatch_wellFormed := by decide +kernel
  basic_declaration := by decide +kernel
  basic_header := by decide +kernel
  basic_body := by
    simp only [basicBodyTokens, dispatch, Dispatch.render, Dispatch.renderElse, actionTokens,
      outputTokens, procedureOrStringTokens, readCharacter, BasicNative.guard,
      BasicNative.rejectCommands, BasicNative.Command.list, List.foldr_cons, List.foldr_nil,
      BasicNative.Command.render, BasicNative.Command.renderElse, BasicNative.Test.render,
      BasicNative.Update.render]
    decide +kernel
  application_header := by decide +kernel
  application_body := by decide +kernel

end Basic
end Silver.ScalarFunctions.Occurrence.Mixed
