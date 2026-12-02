module

public import Silver.PredicateBooleanBodyNative
public import Silver.SourceDeclarations
public import Silver.ScalarAssignmentCurrentSource

@[expose] public section

namespace Silver.Predicate.BooleanBodyNative.SourceChecks
open Silver.SourceBridge

def expectedTokens (text : String) : List String := (Source.lexLine text).getD []
def targetImpl : List String := expectedTokens
  "(Text : String; Context : Body_Context; Position : Literal_Position) return Boolean_Count"
def targetSpec : List String := targetImpl ++ expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Context (Text, Context) and then Position <= Text'Last + 1, Post => Boolean_Target'Result <= Context.Boolean_Names.Count"

/-- Current catalogue-aware assignment source, interpreted by the shared
typed assignment body used by the physical scanner. -/
abbrev assignmentImpl := ScalarFunctions.Occurrence.Mixed.Assignments.Native.header
abbrev assignmentModelSpec := ScalarFunctions.Occurrence.Mixed.Assignments.Native.CurrentSource.modelSpec .boolean
abbrev assignmentSpec := ScalarFunctions.Occurrence.Mixed.Assignments.Native.CurrentSource.runtimeSpec .boolean
abbrev currentAssignment := ScalarFunctions.Occurrence.Mixed.Assignments.Native.implementation .boolean
abbrev currentAssignmentModel := ScalarFunctions.Occurrence.Mixed.Assignments.Native.CurrentSource.modelBody currentAssignment

structure Checked (tokens : List String) : Prop where
  precedence : targetBody.wellFormed = true
  scopes : targetBody.scoped {} = true
  target_body : Source.expressionBody "boolean_target" tokens = some targetBody.render
  target_spec : functionHeader "boolean_target" ";" tokens = some targetSpec
  target_impl : functionHeader "boolean_target" "is" tokens = some targetImpl
  assignment_body : expressionDeclaration "boolean_assignment_model" tokens = some (currentAssignmentModel, [])
  assignment_runtime : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_assignment_body" tokens = some currentAssignment.render
  assignment_model_spec : functionHeader "boolean_assignment_model" ";" tokens = some assignmentModelSpec
  assignment_model_impl : functionHeader "boolean_assignment_model" "is" tokens = some assignmentImpl
  assignment_spec : functionHeader "boolean_assignment_body" ";" tokens = some assignmentSpec
  assignment_impl : functionHeader "boolean_assignment_body" "is" tokens = some assignmentImpl

/-- Structural facts for the retained conditional model only. The current
assignment source above is the catalogue-aware runtime tree. -/
theorem legacy_assignment_structure :
    assignmentBody.wellFormed = true ∧ assignmentBody.scoped {} = true := by
  decide +kernel

end Silver.Predicate.BooleanBodyNative.SourceChecks
