module

public import Silver.ProcedureDeclarationCurrentHelperSource
public import Silver.ProcedureDeclarationHelperWholeSourceParts.ProcedureParameterStep
public import Silver.ProcedureDeclarationHelperWholeSourceParts.ProcedureParametersModel
public import Silver.ProcedureDeclarationHelperWholeSourceParts.ProcedureParametersAt
public import Silver.ProcedureDeclarationHelperWholeSourceParts.AppendProcedureParameter
public import Silver.ProcedureDeclarationHelperWholeSourceParts.ProcedureInputFrameModel
public import Silver.ProcedureDeclarationHelperWholeSourceParts.ProcedureInputFrame
public import Silver.ProcedureDeclarationHelperWholeSourceParts.ProcedurePrefixStep
public import Silver.ProcedureDeclarationHelperWholeSourceParts.ProcedurePrefixModel
public import Silver.ProcedureDeclarationHelperWholeSourceParts.StepResult
public import Silver.ProcedureDeclarationHelperWholeSourceParts.ParameterCursor

@[expose] public section

namespace Silver.ProcedureDeclarationHelperWholeSourceCandidate
open Silver.Compose.ProcedureDeclarationNative

/-- These checks use the reviewed complete native source. The authoritative
adapter binds that token sequence to the freshly certified Ada source. -/
theorem checked : HelperSourceChecks.CoreChecked Output.SourceShape.outputImplementation where
  trees := HelperSourceChecks.core_trees
  headers := by
    intro item member core
    simp only [HelperSourceChecks.headers, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Parts.headers_0
    · exact Parts.headers_1
    · exact Parts.headers_2
    · exact Parts.headers_3
    · exact Parts.headers_4
    · exact Parts.headers_5
    · exact Parts.headers_6
    · exact Parts.headers_7
    · exact Parts.headers_8
    · exact Parts.headers_9
    · exact Parts.headers_10
    all_goals simp [HelperSourceChecks.CoreName] at core
  expressions := by
    intro item member core
    simp only [HelperSourceChecks.expressions, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact Parts.expressions_0
    · exact Parts.expressions_1
    · exact Parts.expressions_2
    · exact Parts.expressions_3
    · simp [HelperSourceChecks.CoreName] at core
  ordinary := by
    intro item member core
    simp only [HelperSourceChecks.ordinary, List.mem_singleton] at member
    subst item
    simp [HelperSourceChecks.CoreName] at core
  loops := by
    intro item member core
    rcases List.mem_cons.mp member with rfl | member
    · exact Parts.loops_0
    rcases List.mem_cons.mp member with rfl | member
    · exact Parts.loops_1
    rcases List.mem_singleton.mp member with rfl
    simp [HelperSourceChecks.CoreName] at core
  stepResult := Parts.stepResult
  parameterCursor := Parts.parameterCursor

theorem prefixModel : ScalarFunctions.Occurrence.Mixed.OutputPrefix.Model.Checked
    Output.SourceShape.outputImplementation where
  stepSpec := Parts.prefixStepDeclaration
  modelSpec := Parts.prefixModelDeclaration
  modelImpl := Parts.prefixModelImplementation
  modelBody := Parts.prefixModelBody

end Silver.ProcedureDeclarationHelperWholeSourceCandidate
