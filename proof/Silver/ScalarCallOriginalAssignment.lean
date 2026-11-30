module

public import Silver.ScalarCallAssignmentObligations
public import Silver.ScalarCallSummaryExecution
public import Silver.ScalarCallInheritedInputs

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Assignments
open Predicate

/-- Carry the selected formal and original byte span through the embedding of
an actual that was already admitted by the whole-call assignment reader. -/
def originalArgument (arg : ScalarAssociations.Entry (Payload Actual)) :
    ScalarAssociations.Entry (Payload ExpressionActual) :=
  (arg.1, ⟨arg.2.span, .ofExisting arg.2.value⟩)

private theorem input_checks (caller : Caller) (flow : Flow) (state : State)
    (checks : ScalarAssociations.Entry (Payload ExpressionActual) → Checker)
    (formals : List ScalarType) (args : List (ScalarAssociations.Entry (Payload Actual))) :
    checkInputs (fun formal arg => arg.2.value.check caller (checks arg) flow formal)
        formals (args.map originalArgument) =
      checkActuals caller.shape caller.analysis flow caller.booleans formals (args.map fun a => a.2.value) := by
  induction formals generalizing args with
  | nil => cases args <;> rfl
  | cons formal formals ih =>
    cases args with
    | nil => rfl
    | cons a rest =>
      change (_ && _) = (_ && _)
      have checked : (originalArgument a).2.value.check caller (checks (originalArgument a)) flow formal =
          a.2.value.check caller.shape caller.analysis flow caller.booleans formal :=
        (ExpressionActual.ofExisting_agrees a.2.value caller (checks (originalArgument a))
          (fun _ _ => none) flow formal state).1
      exact congr (congrArg Bool.and checked) (ih rest)

private theorem input_values (caller : Caller) (flow : Flow) (state : State)
    (evaluators : ScalarAssociations.Entry (Payload ExpressionActual) → Evaluator)
    (args : List (ScalarAssociations.Entry (Payload Actual))) :
    evaluateInputs (fun arg => arg.2.value.evaluate (evaluators arg) state) (args.map originalArgument) =
      checkedActuals state (args.map fun a => a.2.value) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, evaluateInputs, checkedActuals, ih]
    have evaluated : (originalArgument a).2.value.evaluate (evaluators (originalArgument a)) state =
        a.2.value.checkedEvaluate state :=
      (ExpressionActual.ofExisting_agrees a.2.value caller (fun _ _ => none)
        (evaluators (originalArgument a)) flow .boolean state).2
    rw [evaluated]

private theorem input_schemas (caller : Caller) (flow : Flow)
    (checks : ScalarAssociations.Entry (Payload ExpressionActual) → Checker)
    (calls : ScalarAssociations.Entry (Payload ExpressionActual) → CallObligations)
    (formals : List ScalarType) (args : List (ScalarAssociations.Entry (Payload Actual))) :
    inputObligations (fun formal arg => arg.2.value.obligations caller (checks arg) (calls arg) flow formal)
        formals (args.map originalArgument) =
      actualsObligations caller.shape caller.analysis flow caller.booleans formals (args.map fun a => a.2.value) := by
  induction formals generalizing args with
  | nil => cases args <;> rfl
  | cons formal formals ih =>
    cases args with
    | nil => rfl
    | cons a rest =>
      change _ ++ _ = _ ++ _
      have schemas : (originalArgument a).2.value.obligations caller (checks (originalArgument a))
          (calls (originalArgument a)) flow formal =
          actualObligations caller.shape caller.analysis flow caller.booleans formal a.2.value :=
        ExpressionActual.ofExisting_obligations ..
      exact congr (congrArg List.append schemas) (ih rest)

/-- The called body and formal order come from the original occurrence lookup.
Local and package calls share this equation, including named actuals whose
written order differs from their selected formal order. -/
theorem original_call {caller : Caller} {entries bodies key} {resolved : Resolved ExpressionActual}
    (found : resolve entries bodies key = some resolved) {args : List (ScalarAssociations.Entry (Payload Actual))}
    (ordered : resolved.arguments = args.map originalArgument) (flow : Flow) (state : State) :
    let actuals := args.map fun a => a.2.value
    let signature := resolved.body.signature
    checkAt (expressionActualOps caller) entries bodies flow key =
        (if checkActuals caller.shape caller.analysis flow caller.booleans signature.formals actuals
         then some signature.result else none) ∧
      evaluateAt (expressionActualOps caller) entries bodies state key =
        ((checkedActuals state actuals).bind fun values =>
          if checkArguments signature.formals values then
            (resolved.body.execute state values).bind fun value =>
              if signature.result.contains value then some value else none
          else none) ∧
      expressionCallObligations caller entries bodies flow key =
        actualsObligations caller.shape caller.analysis flow caller.booleans signature.formals actuals := by
  dsimp only
  constructor
  · simp only [checkAt, check, found, Option.bind_some, ordered, expressionActualOps]
    rw [input_checks caller flow state]
  constructor
  · simp only [evaluateAt, evaluate, found, Option.bind_some, ordered, expressionActualOps]
    rw [input_values caller flow]
  · simp only [expressionCallObligations, callObligationsAt, Occurrence.callObligations, found, ordered]
    exact input_schemas ..

private theorem original_list (args : List (ScalarAssociations.Entry (Payload ExpressionActual)))
    (inherited : ∀ arg ∈ args, ∃ actual, arg.2.value = .ofExisting actual) :
    ∃ earlier : List (ScalarAssociations.Entry (Payload Actual)), args = earlier.map originalArgument := by
  induction args with
  | nil => exact ⟨[], rfl⟩
  | cons arg rest ih =>
    obtain ⟨value, matched⟩ := inherited arg List.mem_cons_self
    obtain ⟨earlier, tail⟩ := ih fun a member => inherited a (List.mem_cons_of_mem _ member)
    exact ⟨(arg.1, ⟨arg.2.span, value⟩) :: earlier,
      congr (congrArg List.cons (show arg = originalArgument (arg.1, ⟨arg.2.span, value⟩) from by
        rcases arg with ⟨slot, span, term⟩
        cases matched
        rfl)) tail⟩

/-- Recover the previously admitted actuals in formal order from the written
source. A named selector changes which slot is selected, leaving its payload
and byte span with that slot. Bare calls have no argument occurrences. -/
theorem original_order {file : OriginalFile} {ctx catalog mask facts tv nv p kind call}
    (source : WrittenCallAt file.text ctx catalog mask (inheritedGrammar file.prefixBytes ctx facts tv nv) p kind call)
    {bodies} {resolved : Resolved ExpressionActual}
    (found : resolve (call.materialize file p kind).nested bodies (call.entry file p kind ReadExpression.term).key =
      some resolved) :
    ∃ args : List (ScalarAssociations.Entry (Payload Actual)),
      resolved.arguments = args.map originalArgument ∧
      args.map Prod.fst = List.range' resolved.body.firstFormal resolved.body.signature.formals.length := by
  have legacy {formal p input} (hit : InheritedAt file.prefixBytes ctx facts formal p input) :
      ∃ actual, input.value = .atom (.ofExisting actual) := by cases hit; exact ⟨_, rfl⟩
  have input (arg) (member : arg ∈ call.args.written) : ∃ actual, arg.input.value = .atom (.ofExisting actual) := by
    have original : InheritedAt file.prefixBytes ctx facts _ _ arg.input := source.payloads arg member
    exact legacy original
  have children : call.nested = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro arg member
    obtain ⟨actual, eq⟩ := input arg member
    rw [eq]
    rfl
  let root := call.entry file p kind ReadExpression.term
  have rootOnly : Occurrence.lookup (call.materialize file p kind).nested root.key = some root := by
    simp only [WrittenCall.materialize, ReadExpression.call, children, Occurrence.lookup, decide_true,
      List.filter_cons_of_pos, List.filter_nil, ↓reduceIte, root]
  obtain ⟨entry, located, _, order, keys⟩ := resolve_source found
  have named : entry = root := Option.some.inj (located.symm.trans rootOnly)
  rw [named] at order
  obtain ⟨args, same⟩ := original_list resolved.arguments (fun arg present => by
    obtain ⟨written, member, rfl⟩ := List.mem_map.mp (order.mem_iff.mpr present)
    obtain ⟨value, eq⟩ := input written member
    exact ⟨value, congrArg ReadExpression.term eq⟩)
  refine ⟨args, same, ?_⟩
  rw [same, List.map_map] at keys
  exact keys

end Silver.ScalarFunctions.Occurrence.Mixed.Assignments
