module

public import Silver.ScalarCallExpressionObligations
public import Silver.ScalarExpressionFunctionBody

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Occurrence

def Result.term : Result → ExpressionActual
  | .integer checked => .integer checked.original.value.term
  | .boolean checked => .boolean checked.original.value.term

def Result.entries : Result → List (Entry ExpressionActual)
  | .integer checked => checked.original.value.entries
  | .boolean checked => checked.original.value.entries

def Result.obligations (result : Result) (caller : Caller) (bodies : Bodies)
    (flow : Predicate.Flow) (domain : ScalarType) : List Predicate.Obligation :=
  result.term.obligations caller (checkAt (expressionActualOps caller) result.entries bodies)
    (expressionCallObligations caller result.entries bodies) flow domain

/-- The result conversion uses the declared return subtype. These checks are
collected when the definition is admitted, including an unused definition;
they are not conditional on reaching a call site. -/
theorem readResult_checked {readers : Readers text} {caller bodies position flow domain result}
    (accepted : readResult readers caller bodies position flow domain = some result) :
    result.term.check caller (checkAt (expressionActualOps caller) result.entries bodies) flow domain = true := by
  unfold readResult at accepted
  split at accepted
  · contradiction
  · cases domain with
    | array => contradiction
    | integer target =>
      obtain ⟨checked, parsed, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      split at accepted
      · rename_i fit
        cases accepted
        obtain ⟨r, _, tail⟩ := Option.bind_eq_some_iff.mp parsed
        obtain ⟨bounds, inferred, done⟩ := Option.bind_eq_some_iff.mp tail
        cases done
        change r.value.term.infer (checkAt (expressionActualOps caller) r.value.entries bodies) flow = some bounds at inferred
        simp only [Result.term, Result.entries, ExpressionActual.check, inferred, Option.any_some,
          fit.1, fit.2, Bool.not_false, Bool.and_self]
      · contradiction
    | boolean =>
      obtain ⟨checked, parsed, rfl⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨r, _, tail⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨flows, analyzed, done⟩ := Option.bind_eq_some_iff.mp tail
      cases done
      change r.value.term.analyze caller (checkAt (expressionActualOps caller) r.value.entries bodies) flow = some flows at analyzed
      change (r.value.term.analyze caller (checkAt (expressionActualOps caller) r.value.entries bodies) flow).isSome = true
      rw [analyzed]
      rfl

theorem readResult_obligations {readers : Readers text} {caller bodies position flow domain result}
    (accepted : readResult readers caller bodies position flow domain = some result) :
    Predicate.discharged (result.obligations caller bodies flow domain) = true :=
  expressionActualObligations_complete caller _ _ (expressionCallObligations_complete caller result.entries bodies)
    flow domain result.term (readResult_checked accepted)

theorem readResult_obligations_valid {readers : Readers text} {caller bodies position flow domain result}
    (accepted : readResult readers caller bodies position flow domain = some result) :
    ∀ check ∈ result.obligations caller bodies flow domain, check.Valid := by
  have all := List.all_eq_true.mp (readResult_obligations accepted)
  exact fun check member => Predicate.Obligation.discharge_sound (all check member)

end Silver.ScalarFunctions.ExpressionFunctions
