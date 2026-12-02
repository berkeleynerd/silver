module

public import Silver.ScalarCallOriginalTextRelations
public import Silver.ScalarCallTextOperandCounts
public import Silver.ScalarCallStringPrefixes

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Compose Initializers Predicate

/-- The original operand supplies the cursor and call table. The two physical
flows are the inputs available to the next operator of a Boolean chain. -/
structure ConditionReading where
  original : Parsed BooleanOperand
  whenTrue : ActiveFlow
  whenFalse : ActiveFlow

def ConditionReading.result (reading : ConditionReading) : ConditionResult :=
  ⟨reading.original.after, reading.whenTrue, reading.whenFalse⟩

/-- The String and Character alternatives after relation classification. Both
operands are checked against their combined original call table on entry. -/
def readTextCondition (ctx : ParseContext) (integers : Grammar text IntegerOperand) (kind : TextKind)
    (p : Nat) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies) : Option ConditionReading :=
  if ctx.pure then none else do
    let parsed ← (originalTextRelations ctx integers kind).read p
    match parsed.value.term with
    | .textCompare relation =>
      let checker := checkAt (expressionActualOps (callerAt ctx)) parsed.value.entries bodies
      let left ← relation.left.inferLength relation.names (callerAt ctx) checker (model facts)
      let right ← relation.right.inferLength relation.names (callerAt ctx) checker (model facts)
      if relation.operandsFit && relation.op.accepts facts.path left right &&
          StringPrefixes.pair ctx.elaborating kind relation (callerAt ctx) checker (model facts) then
        some ⟨parsed, textBranch facts relation.op left right true, textBranch facts relation.op left right false⟩
      else none
    | _ => none

/-- Every successful Character operand already supplies the exact one-byte
length required by the comparison, including names and indexed Strings. -/
theorem original_character_length {ctx : ParseContext} {g : Grammar text IntegerOperand} {p term}
    (bound : p ≤ text.length + 1) (source : (textGrammar ctx g .character).At p term)
    (names : NamesBoundsValid ctx.names) (caller : Caller) (checker : Checker) (flow : Flow)
    {length : LengthSummary}
    (checked : term.value.term.term.inferLength (TextNames.ofBindings ctx.names) caller checker flow = some length) :
    length = oneCharacter := by
  have original := textGrammar_original bound (((textGrammar ctx g .character).recognizes bound).mpr source)
  exact original.source.character_summary rfl names caller checker flow checked

theorem readTextCondition_sound {file : OriginalFile} {ctx : ParseContext} {integers : Grammar file.prefixBytes IntegerOperand}
    {kind p} {facts : ActiveFlow} {model : ActiveFlow → Flow} {bodies result}
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (names : NamesBoundsValid ctx.names) (source : integers.Original (callerAt ctx) ExpressionActual.integer)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) (path : (model facts).path = facts.path)
    (update : ∀ newPath, model {facts with path := newPath} = {model facts with path := newPath})
    (accepted : readTextCondition ctx integers kind p facts model bodies = some result) :
    (originalTextRelations ctx integers kind).At p result.original ∧
      Facts file (callerAt ctx) ExpressionActual.boolean p result.original ∧
      ActiveBranches ctx model facts (checkAt (expressionActualOps (callerAt ctx)) result.original.value.entries bodies)
        result.original.value.term result.result := by
  unfold readTextCondition at accepted
  split at accepted
  · contradiction
  obtain ⟨parsed, found, rest⟩ := Option.bind_eq_some_iff.mp accepted
  have original := ((originalTextRelations ctx integers kind).recognizes bounded).mp found
  have shape : ∃ relation, parsed.value.term = .textCompare relation := by
    cases original
    exact ⟨_, rfl⟩
  obtain ⟨relation, term⟩ := shape
  rw [term] at rest
  obtain ⟨left, leftOk, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨right, rightOk, finish⟩ := Option.bind_eq_some_iff.mp rest
  split at finish
  · rename_i fits
    cases finish
    refine ⟨original, originalTextRelations_original kind names source started bounded original, ?_⟩
    change ActiveBranches ctx model facts _ parsed.value.term (textResult facts relation.op left right parsed.after)
    rw [term]
    simp only [Bool.and_eq_true] at fits
    exact text_active_branches model path update compatible within leftOk rightOk fits.1.2
  · contradiction

/-- Rebind the selected calls to the reached body environment, keeping the
original table and the physical branch selected by the computed Boolean. -/
theorem ConditionReading.execution {file : OriginalFile} {ctx : ParseContext} {p} {facts : ActiveFlow}
    {model : ActiveFlow → Flow} {static reached : Bodies}
    {reading : ConditionReading} (original : Facts file (callerAt ctx) ExpressionActual.boolean p reading.original)
    (branches : ActiveBranches ctx model facts (checkAt (expressionActualOps (callerAt ctx)) reading.original.value.entries static)
      reading.original.value.term reading.result)
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ incoming, body.Sound ((callerAt ctx).Allows incoming))
    {state : State} (allowed : (callerAt ctx).Allows (model facts) state) :
    ∃ truth, reading.original.value.term.evaluate
        (evaluateAt (expressionActualOps (callerAt ctx)) reading.original.value.entries reached) state = some truth ∧
      (callerAt ctx).Allows (model (outcome reading.result truth)) state := by
  have checked := branches.checked
  rw [checkAt_declarations _ _ same] at checked
  exact reading.original.value.term.sound (checked_execution (expressionActualOps_sound _) original.readable safe)
    original.term allowed checked

end Silver.ScalarFunctions.Occurrence.Mixed
