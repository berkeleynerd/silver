module

public import Silver.ProtectedActionExpressions
public import Silver.ScalarCallNativeInputMeaning

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionInputs
open Compose Predicate ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed

/-- The common input reader cannot introduce an array or nested call into a
closed action. This covers output-prefix and return inputs as well as ordinary
scalar actuals, over their complete formal domains. -/
theorem input {file : OriginalFile} {ctx mask facts model bodies ints conds formal position result}
    (empty : ctx.arrayNames = []) (integer : ActionExpressions.GrammarOnly ints actionInteger)
    (condition : ActionExpressions.ConditionOnly conds)
    (source : (reachedInputs file ctx mask facts model bodies ints conds).At formal position result) :
    actionExpression result.value = true := by
  cases source with
  | array _ _ original =>
    have member := original.member
    rw [empty] at member
    contradiction
  | boolean _ _ _ original =>
    have allowed := condition original
    simpa only [actionExpression, Parsed.input, allowed.2, List.isEmpty_nil, Bool.true_and] using allowed.1
  | integer _ _ _ original _ _ _ =>
    have allowed := integer original
    simpa only [actionExpression, Parsed.input, allowed.2, List.isEmpty_nil, Bool.true_and] using allowed.1

/-- The current native input's successful read carries this same scalar-only
term and empty occurrence list, using the physical protected catalogue at
every recursive depth. -/
theorem read {file : OriginalFile} {ctx catalog policy facts model bodies lengths formal position result}
    (locked : catalog.role = .protectedAction) (empty : ctx.arrayNames = []) (pure : ctx.pure = true)
    (effects : ctx.argumentEffectsAllowed = false) (lengthOnly : ActionExpressions.ConditionOnly lengths)
    (bounded : position ≤ file.prefixBytes.length + 1)
    (parsed : NativeInput.readAt file ctx catalog policy facts model bodies lengths formal position = some result) :
    actionExpression result.value = true := by
  let readers := reachedSource file ctx catalog policy.mask model bodies lengths
  let grammar := reachedInputs file ctx policy.mask facts model bodies
    (readers.integer policy.mode facts) (readers.condition policy.mode)
  have original := (grammar.recognizes formal position result bounded).mp parsed
  have allowed := ActionExpressions.source (file := file) (mask := policy.mask)
    (model := model) (bodies := bodies) locked empty pure effects lengthOnly
  exact input empty (allowed.integer _ _) (allowed.condition _) original

end Silver.Packages.ProtectedObjects.ActionInputs
