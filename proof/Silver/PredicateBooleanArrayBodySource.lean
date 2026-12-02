module

public import Silver.PredicateBooleanArrayBodyNative
public import Silver.SourceDeclarations
public import Silver.ScalarBooleanArrayAssignmentNative

@[expose] public section

namespace Silver.Predicate.BooleanArrayBodyNative.SourceChecks
open Silver.SourceBridge

def expectedTokens (text : String) : List String := (Source.lexLine text).getD []
def targetImpl : List String := expectedTokens
  "(Text : String; Context : Body_Context; Position : Literal_Position) return Array_Bindings.Binding_Count"
def targetSpec : List String := targetImpl ++ expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Context (Text, Context) and then Position <= Text'Last + 1, Post => Array_Target'Result <= Context.Array_Names.Count"

abbrev assignmentImpl := ScalarFunctions.Occurrence.Mixed.ArrayWriteNative.signature
abbrev assignmentModelSpec := assignmentImpl ++ ScalarFunctions.Occurrence.Mixed.ArrayWriteNative.modelAspects
abbrev assignmentSpec := assignmentImpl ++ ScalarFunctions.Occurrence.Mixed.ArrayWriteNative.booleanAspects
abbrev currentAssignment := ScalarFunctions.Occurrence.Mixed.ArrayWriteNative.booleanTree

structure Checked (tokens : List String) : Prop where
  precedence : targetBody.wellFormedRoot = true
  scopes : targetBody.scoped {} = true
  component : ScalarFunctions.Occurrence.Mixed.ArrayWriteNative.TargetChecked tokens
  target_body : qualifiedExpressionBody "array_target" tokens = some targetBody.render
  target_spec : functionHeader "array_target" ";" tokens = some targetSpec
  target_impl : functionHeader "array_target" "is" tokens = some targetImpl
  assignment_body : expressionDeclaration "boolean_array_assignment_model" tokens = some (currentAssignment.render .model, [])
  assignment_runtime : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_array_assignment_body" tokens = some (currentAssignment.render .executable)
  assignment_model_spec : functionHeader "boolean_array_assignment_model" ";" tokens = some assignmentModelSpec
  assignment_model_impl : functionHeader "boolean_array_assignment_model" "is" tokens = some assignmentImpl
  assignment_spec : functionHeader "boolean_array_assignment_body" ";" tokens = some assignmentSpec
  assignment_impl : functionHeader "boolean_array_assignment_body" "is" tokens = some assignmentImpl

/-- Structural facts for the retained conditional model only. The current
assignment source above is the catalogue-aware runtime tree. -/
theorem legacy_assignment_structure :
    assignmentBody.wellFormedRoot = true ∧ assignmentBody.scoped {} = true := by
  decide +kernel

end Silver.Predicate.BooleanArrayBodyNative.SourceChecks
