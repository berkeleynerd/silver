module

public import Silver.ScalarWorkerBasicStatements
public import Silver.PredicateScalarBodySource
public import Silver.PredicateBooleanBodySource
public import Silver.PredicateArrayBodySource
public import Silver.PredicateBooleanArrayBodySource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerSource
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached
open ApplicationPackages SourceBridge WorkerScanner

/-- Each assignment runtime body, its forward contract and its direct target
helpers are selected from the same compiler token stream. Ghost models remain
native contract checks; they are not substituted for runtime evaluation. -/
structure AssignmentSources (tokens : List String) : Prop where
  integer : ScalarBodyNative.SourceChecks.Checked tokens
  boolean : BooleanBodyNative.SourceChecks.Checked tokens
  integerArray : ArrayBodyNative.SourceChecks.Checked tokens
  booleanArray : BooleanArrayBodyNative.SourceChecks.Checked tokens
  component : ArrayWriteNative.ComponentChecked tokens

/-- Same-tree witnesses for the actual worker-backed statement arms. The
source equality and complete returned value name the same canonical AST and
worker arguments. No success assumption removes a rejecting branch. -/
structure AssignmentInterpretation (tokens : List String) (w : PhysicalWorkers) : Prop where
  sources : AssignmentSources tokens
  integer :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "scalar_assignment_body" tokens =
      some ((Assignments.Native.implementation .integer).render) ∧
    ∀ {file} (s : BasicStatement.Site file), basicArms w s .scalarAssignment =
      Basic.Outcome.ordinary ((Assignments.Native.implementation .integer).execute
        (scalar w file.prefixBytes s.ctx) s.ctx.model s.catalog s.before)
  boolean :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_assignment_body" tokens =
      some ((Assignments.Native.implementation .boolean).render) ∧
    ∀ {file} (s : BasicStatement.Site file), basicArms w s .booleanAssignment =
      Basic.Outcome.ordinary ((Assignments.Native.implementation .boolean).execute
        (scalar w file.prefixBytes s.ctx) s.ctx.model s.catalog s.before)
  integerArray :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "array_assignment_body" tokens =
      some ArrayWriteNative.integerTree.render ∧
    ∀ {file} (s : BasicStatement.Site file), basicArms w s .arrayAssignment =
      Basic.Outcome.ordinary (ArrayWriteNative.integerTree.eval
        (ArrayWriteNative.inputAt file s.ctx.model s.catalog s.before)
        (array w file.prefixBytes s.ctx) ScalarExpression.Native.fullInvalid ScalarExpression.Native.fullInvalid)
  booleanArray :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_array_assignment_body" tokens =
      some (ArrayWriteNative.booleanTree.render .executable) ∧
    ∀ {file} (s : BasicStatement.Site file), basicArms w s .booleanArrayAssignment =
      Basic.Outcome.ordinary (ArrayWriteNative.booleanTree.eval
        (ArrayWriteNative.inputAt file s.ctx.model s.catalog s.before)
        (array w file.prefixBytes s.ctx) 0 NativeInput.invalid (invalidCondition s.before.scan.facts, ScalarReadEffects.noReads))
  target :
    expressionDeclaration "boolean_target_component" tokens = some (ArrayWriteNative.targetTree.render, []) ∧
    ∀ (i : ArrayWriteNative.Input) (ctx : Predicate.Native.Context),
      ArrayWriteNative.booleanTargetComponent i (array w i.text ctx) =
        ArrayWriteNative.targetTree.eval i (array w i.text ctx)
  component :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_component" tokens =
      some ArrayWriteNative.componentTree.render ∧
    ∀ (i : ArrayWriteNative.Input) (ctx : Predicate.Native.Context),
      ArrayWriteNative.TargetTree.eval i (array w i.text ctx) .component =
        ArrayWriteNative.componentTree.eval i.componentArgs (array w i.text ctx)

theorem AssignmentSources.interpreted {tokens} (s : AssignmentSources tokens) (w : PhysicalWorkers) :
    AssignmentInterpretation tokens w where
  sources := s
  integer := ⟨s.integer.assignment_runtime, fun _ => rfl⟩
  boolean := ⟨s.boolean.assignment_runtime, fun _ => rfl⟩
  integerArray := ⟨s.integerArray.assignment_body, fun _ => rfl⟩
  booleanArray := ⟨s.booleanArray.assignment_runtime, fun _ => rfl⟩
  target := ⟨s.booleanArray.component.body, fun _ _ => rfl⟩
  component := ⟨s.component.body, fun _ _ => rfl⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerSource
