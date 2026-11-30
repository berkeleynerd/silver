module

public import Silver.ApplicationPackageSourceEffects

@[expose] public section

namespace Silver.ApplicationPackageBodies.Basic
open Compose Predicate ApplicationPackages ApplicationPackageCalls
open ApplicationPackageSourceEffects.SourceFrames

private theorem function_arguments_same {left right : Predicate.Native.Context} {text input info frame slots xs ys}
    (context : left.model = right.model)
    (one : FunctionArgumentsAt text left input info frame slots xs)
    (two : FunctionArgumentsAt text right input info frame slots ys) : xs = ys := by
  induction one generalizing ys with
  | nil => cases two; rfl
  | cons head _ ih =>
    cases two with
    | cons other rest =>
      rw [← context] at other
      rw [(actual_unique head other).1, ih rest]

private theorem procedure_arguments_model {left right : Predicate.Native.Context} {text input info frame slots xs}
    (context : left.model = right.model) (one : ProcedureArgumentsAt text left input info frame slots xs) :
    ProcedureArgumentsAt text right input info frame slots xs := by
  induction one with
  | nil => exact .nil
  | value mode head _ ih =>
    rw [context] at head
    exact .value mode head ih
  | target mode target after _ ih =>
    rw [context] at target ⊢
    exact .target mode target after ih

theorem FunctionCallAt.unique {left right : Predicate.Native.Context} {text input info position xs ys}
    (context : left.model = right.model)
    (one : FunctionCallAt text left input info position xs)
    (two : FunctionCallAt text right input info position ys) : xs = ys := by
  rcases xs with ⟨callee, xs⟩
  rcases ys with ⟨other, ys⟩
  obtain ⟨selected, frame, rows, trace, args⟩ := one
  obtain ⟨selected', frame', rows', trace', args'⟩ := two
  dsimp only at selected selected' trace trace' args args'
  rw [← context] at selected' trace'
  cases selected.trans selected'.symm
  have same := list_syntax trace trace'
  rw [function_arguments_same context (same.function_arguments args) args']

theorem ProcedureCallAt.unique {left right : Predicate.Native.Context} {text input info position xs ys}
    (context : left.model = right.model)
    (one : ProcedureCallAt text left input info position xs)
    (two : ProcedureCallAt text right input info position ys) : xs = ys := by
  rcases xs with ⟨callee, xs⟩
  rcases ys with ⟨other, ys⟩
  obtain ⟨selected, frame, rows, trace, args⟩ := one
  obtain ⟨selected', frame', rows', trace', args'⟩ := two
  dsimp only at selected selected' trace trace' args args'
  rw [← context] at selected' trace'
  cases selected.trans selected'.symm
  have same := list_syntax trace trace'
  have sameArgs := procedure_arguments_model context (same.procedure_arguments args)
  rw [sameArgs.unique args']

end Silver.ApplicationPackageBodies.Basic

namespace Silver.ApplicationPackageBodies.SourceSyntax
open ApplicationPackages Compose Predicate

/-- The native dispatch, actual-list source spans, formal modes and inherited
Basic reader determine the lowered statement for any two original readings. -/
theorem BasicCodeAt.unique {calls names source result otherResult left right}
    (one : BasicCodeAt calls names source result left) (two : BasicCodeAt calls names source otherResult right) :
    left = right := by
  cases one with
  | inherited selected _ reading =>
    cases two with
    | inherited _ _ other => exact congrArg SourceStatement.lower (basicStep_unique reading other)
    | functionCall _ wrong _ _ | procedureCall _ wrong _ _ => simp [selected] at wrong
  | functionCall context selected _ reading =>
    cases two with
    | inherited wrong _ _ | procedureCall _ wrong _ _ => simp [selected] at wrong
    | functionCall otherContext _ _ other =>
      rw [Basic.FunctionCallAt.unique (context.trans otherContext.symm) reading other]
  | procedureCall context selected _ reading =>
    cases two with
    | inherited wrong _ _ | functionCall _ wrong _ _ => simp [selected] at wrong
    | procedureCall otherContext _ _ other =>
      rw [Basic.ProcedureCallAt.unique (context.trans otherContext.symm) reading other]

end Silver.ApplicationPackageBodies.SourceSyntax
