module

public import Silver.ScalarCallResultObligations
public import Silver.ScalarExpressionFunctionPackage
public import Silver.PredicateChecks

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Occurrence Compose Predicate Packages

def Result.checks (result : Result) (caller : Caller) (bodies : Bodies)
    (flow : Flow) (domain : ScalarType) : List Predicate.Check :=
  (result.obligations caller bodies flow domain).map Predicate.Check.path

theorem readResult_checks_fragment {readers : Readers text} {caller bodies position flow domain result}
    (accepted : readResult readers caller bodies position flow domain = some result) :
    ∀ check ∈ result.checks caller bodies flow domain, check.InFragment := by
  intro check present
  obtain ⟨schema, member, rfl⟩ := List.mem_map.mp present
  exact List.all_eq_true.mp (readResult_obligations accepted) schema member

theorem readBody_obligations {readers : Readers text} {caller bodies position flow domain body}
    (accepted : readBody readers caller bodies position flow domain = some body) :
    Predicate.discharged (body.result.obligations caller bodies flow domain) = true := by
  dsimp only [readBody] at accepted
  split at accepted
  · contradiction
  · obtain ⟨result, returned, last⟩ := Option.bind_eq_some_iff.mp accepted
    split at last
    · contradiction
    · cases last
      exact readResult_obligations returned

/-- The body punctuation and typed operand are read from the original file.
Every collected check belongs to the existing normalized endpoint fragment;
no synthetic `return` token or alternate author source is introduced. -/
theorem readBody_source_checks {file : OriginalFile} {readers : Readers file.prefixBytes}
    {caller bodies position flow domain body} (started : file.first ≤ position)
    (bounded : position ≤ file.prefixBytes.length + 1) (original : readers.Original caller)
    (accepted : readBody readers caller bodies position flow domain = some body) :
    ∃ start close, BodyAt readers caller position body start close ∧
      ∀ check ∈ body.result.checks caller bodies flow domain, check.InFragment := by
  obtain ⟨start, close, source, _, _, returned⟩ := readBody_source started bounded original accepted
  exact ⟨start, close, source, readResult_checks_fragment returned⟩

/-- The declaration's own header supplies the result domain and complete
formal frame. This theorem applies before any invocation, including a
definition which is never used by the remaining program. -/
theorem readLocal_obligations {file : OriginalFile} {grammars outer arguments earlier body}
    (accepted : readLocal file grammars outer arguments earlier = some body) :
    let frame := functionHeaderFrame file.prefixBytes outer arguments
    let ctx := boundContext frame (parameterFrame file.prefixBytes frame)
    let sig := localSignature file.prefixBytes outer arguments
    Predicate.discharged (body.result.obligations (callerAt ctx) earlier (initialFlow ctx) sig.result) = true := by
  dsimp only [readLocal] at accepted
  split at accepted
  · obtain ⟨read, parsed, last⟩ := Option.bind_eq_some_iff.mp accepted
    split at last
    · cases last; exact readBody_obligations parsed
    · contradiction
  · contradiction

theorem readPackage_obligations {file : OriginalFile} {grammars globals info prior body}
    (accepted : readPackage file grammars globals info prior = some body) :
    let h := packageHeader file.prefixBytes globals info
    Predicate.discharged (body.result.obligations (callerAt h.context)
      (prior.bodies (initialState h.signature.info.stateSchema)) (initialFlow h.context) h.item.resultDomain) = true := by
  dsimp only [readPackage] at accepted
  split at accepted
  · obtain ⟨read, parsed, last⟩ := Option.bind_eq_some_iff.mp accepted
    split at last
    · cases last; exact readBody_obligations parsed
    · contradiction
  · contradiction

/-- The exact package completion which supplies the native closing cursor and
stored read mask also supplies these original result schemas. Refinement
visibility in the external producer does not change this declared-domain
body check or excuse any required physical proof task. -/
theorem readPackageCompletion_schemas {file : OriginalFile} {grammars globals info prior out}
    (started : file.first ≤ globals.position)
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (completed : readPackageCompletion file grammars globals info prior = some out) :
    let h := packageHeader file.prefixBytes globals info
    ∃ body start close,
      readPackage file grammars globals info prior = some body ∧
      BodyAt (grammars h.context h.catalog) (callerAt h.context) h.frame.position body start close ∧
      out = h.finish globals body.after (h.bodyReads body).stateReads ∧
      ∀ check ∈ body.result.checks (callerAt h.context)
        (prior.bodies (initialState h.signature.info.stateSchema)) (initialFlow h.context) h.item.resultDomain,
        check.InFragment := by
  obtain ⟨body, parsed, rfl⟩ := Option.map_eq_some_iff.mp completed
  obtain ⟨_, _, start, close, source, _, _, returned⟩ := readPackage_source started grammatical parsed
  exact ⟨body, start, close, parsed, source, rfl, readResult_checks_fragment returned⟩

end Silver.ScalarFunctions.ExpressionFunctions
