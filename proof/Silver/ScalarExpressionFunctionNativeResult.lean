module

public import Silver.ScalarExpressionFunctionPackageSourceReaders
public import Silver.ScalarCallRoutineReturn

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.NativeBody
open Compose Predicate Occurrence Occurrence.Mixed

/-- Function_Result_At synthesizes a scalar formal. Both scalar alternatives
return the same original operand and nested-call table as the declaration.
The Boolean reader supplies the analysis of its reached branches. -/
theorem result_input {file : OriginalFile} {ctx : ParseContext} {facts : ActiveFlow}
    {model : ActiveFlow → Flow} {bodies : Bodies} {mask : PackageBindings.NameSpan}
    {integers : Grammar file.prefixBytes IntegerOperand} {conditions : ConditionGrammar file.prefixBytes}
    (mark : FunctionTypeResult) {position : Nat} (started : file.first ≤ position)
    (bounded : position ≤ file.prefixBytes.length + 1) (valid : conditions.Valid ctx model bodies)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) :
    (readResult (PackageShape.atDeclaration integers conditions facts) (callerAt ctx) bodies position
      (model facts) (RoutineReturn.domain mark)).map Result.originalInput =
    readReachedInput file ctx mask facts model bodies integers conditions (RoutineReturn.formal mark) position := by
  by_cases zero : position = 0
  · simp only [readResult, readReachedInput, zero, ↓reduceIte, Option.map_none]
  cases kind : mark.kind with
  | integer =>
    simp only [readResult, readReachedInput, RoutineReturn.domain, RoutineReturn.formal, kind, zero, ↓reduceIte,
      checkInteger, PackageShape.atDeclaration]
    cases parsed : integers.read position with
    | none => rfl
    | some row =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases measured : row.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) row.value.entries bodies)
          (model facts) with
      | none => rfl
      | some bounds =>
        cases empty : bounds.isEmpty <;> cases fits : bounds.included mark.bounds <;>
          simp [empty, fits, Result.originalInput]
  | boolean =>
    simp only [readResult, readReachedInput, RoutineReturn.domain, RoutineReturn.formal, kind, zero, ↓reduceIte,
      checkBoolean, PackageShape.atDeclaration, PackageShape.atFlow]
    cases parsed : conditions.read facts position with
    | none => rfl
    | some row =>
      have branches := (valid started bounded compatible within ((conditions.recognizes bounded).mp parsed)).branches.checked
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, branches]
      rfl

end Silver.ScalarFunctions.ExpressionFunctions.NativeBody
