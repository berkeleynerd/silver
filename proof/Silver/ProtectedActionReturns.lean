module

public import Silver.ProtectedActionInputs
public import Silver.ScalarCallRoutineReturn

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionReturns
open Compose Predicate ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed

/-- The original return keyword and scalar input reader retain the action's
catalogue and reached facts. The result cannot introduce a nested call or an
array term, including when the enclosing operation is never invoked. -/
theorem read {file : OriginalFile} {ctx catalog scan bodies lengths resultType result}
    (locked : catalog.role = .protectedAction) (closed : ClosedFunctionContext ctx)
    (disabled : ctx.procedureEffects = false)
    (lengthOnly : ActionExpressions.ConditionOnly lengths)
    (parsed : RoutineReturn.read file ctx catalog scan bodies lengths resultType = some result) :
    actionExpression result.value = true := by
  have effects : ctx.argumentEffectsAllowed = false := by
    simp only [ParseContext.argumentEffectsAllowed, closed.noArguments, disabled, Bool.or_false]
  dsimp only [RoutineReturn.read] at parsed
  split at parsed
  · contradiction
  · exact ActionInputs.read locked closed.noArrays closed.pure effects lengthOnly
      (fixedAfter_result_bound _ _ "return" true (by decide)) parsed

/-- A positive native return supplies the same original result and its full
read-effect projection. The scalar restriction follows from that source read. -/
theorem native {file : OriginalFile} {ctx catalog scan bodies lengths resultType}
    (locked : catalog.role = .protectedAction) (closed : ClosedFunctionContext ctx)
    (disabled : ctx.procedureEffects = false)
    (lengthOnly : ActionExpressions.ConditionOnly lengths)
    (accepted : (RoutineReturn.native file ctx catalog scan bodies lengths resultType).after ≠ 0) :
    ∃ result, RoutineReturn.read file ctx catalog scan bodies lengths resultType = some result ∧
      RoutineReturn.native file ctx catalog scan bodies lengths resultType =
        NativeInput.parsedResult ⟨ctx, catalog, none⟩ result ∧
      actionExpression result.value = true := by
  obtain ⟨result, parsed, projected⟩ := RoutineReturn.native_accepted accepted
  exact ⟨result, parsed, projected, read locked closed disabled lengthOnly parsed⟩

end Silver.Packages.ProtectedObjects.ActionReturns
