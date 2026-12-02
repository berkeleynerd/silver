module

public import Silver.ScalarCallConditionNativeRouted

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Compose Initializers Predicate ScalarReadEffects

variable {file : OriginalFile}

attribute [local irreducible] reachedSource selectedBodies

/-- Route the literal Relation_Model body with the actual callee functions.
The Integer equation is needed only at bounded cursors at or after this call.
Character and String branches are supplied by their original reader equations;
no equation for the complete relation result is a premise. -/
theorem relation_from_branches (s : Site file) (helpers : Native.ScalarHelpers.Calls)
    (meaning : Native.ScalarHelpers.PrimitiveMeaning helpers)
    (definitions : Native.ScalarHelpers.DefinitionEquations helpers)
    (ready : ReachedContext (file := file) s.context.model s.model s.bodies s.lengths)
    (calls : RelationCalls) (boolean : Relation) (facts : ActiveFlow) {p : Nat}
    (start : file.first ≤ p) (legal : s.inputs.outputDomain p facts facts.count)
    (zero : (s.model facts).scalars 0 = none)
    (classify : calls.classify s.inputs.frame p = (s.calls helpers).classify s.inputs.frame p)
    (integer : ∀ q, p ≤ q → q ≤ file.prefixBytes.length + 1 →
      calls.integer s.inputs.frame q facts =
        integerResult s.inputs.effects s.bodies (s.model facts) ((s.integers facts).read q))
    (scalar : ∀ q l r op, q ≤ file.prefixBytes.length + 1 →
      calls.scalarCondition s.inputs.frame p q facts l r op =
        fromScalarCondition (Native.ScalarHelpers.fullScalarCondition helpers file.prefixBytes s.context p q facts l r op))
    (character : calls.character s.inputs.frame p facts = (s.calls helpers).character s.inputs.frame p facts)
    (string : stringBody.eval calls.string s.inputs.frame p facts =
      stringBody.eval (s.calls helpers).string s.inputs.frame p facts)
    (booleans : boolean s.inputs.frame p facts = project s.inputs.effects facts ((s.option .boolean).read facts p)) :
    relationBody.eval calls boolean s.inputs.frame p facts = project s.inputs.effects facts (s.relations.read facts p) := by
  have reference := relation_projection s helpers meaning definitions ready boolean facts start legal zero booleans
  have entry : p ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (OriginalFile.first_pos ready.original) start)
  by_cases hasLength : (lengthAt file.prefixBytes s.context.model p false).after ≠ 0
  · have present : (lengthAt s.inputs.frame.text s.inputs.frame.context p false).after ≠ 0 := hasLength
    apply Eq.trans ?_ reference
    simp [RelationBody.eval, relationBody, entry, present, classify]
  have missing : (lengthAt file.prefixBytes s.context.model p false).after = 0 := Classical.not_not.mp hasLength
  have absent : (lengthAt s.inputs.frame.text s.inputs.frame.context p false).after = 0 := missing
  cases choice : (s.calls helpers).classify s.inputs.frame p with
  | integer =>
    have original : s.readers.Valid s.context.model s.model s.bodies := by
      unfold Site.readers reachedSource
      exact reachedDepth_valid ready _
    have flow := legal.2.2.1
    have ints : (s.integers facts).Original (callerAt s.context.model) ExpressionActual.integer :=
      (reachedLevel_valid ready original).integer s.policy.mode facts flow.2.compatible flow.1
    have counted (q v) (ok : (s.integers facts).At q v) : v.value.term.readCount ≤ ScalarExpression.maxOperands := ok.2
    have actualChoice : calls.classify s.inputs.frame p = .integer := classify.trans choice
    have routed := scalar_relation_projection s.context s.cells s.catalog s.policy facts s.model s.bodies s.integers
      ints counted (fun _ _ b parsed => integer_level_target legal.1.2.1.2.2.1.1 b parsed.1)
      helpers meaning definitions legal.1.1 legal.1.2.1 flow zero calls boolean start legal.2.1 entry
      actualChoice missing integer scalar
    have selected : operandKind file s.context.model s.catalog s.policy.mask p = .integer := by
      have same := (Classifier.meaning file s.context.model s.catalog s.policy.mask legal.2.1).symm
      change operandKind file s.context.model s.catalog s.policy.mask p =
        ((s.calls helpers).classify s.inputs.frame p).kind at same
      simpa only [choice, Operand.kind] using same
    change _ = project _ _ ((s.option (relationKind file s.context.model s.catalog s.policy.mask p)).read facts p)
    rw [relationKind, ite_eq_right hasLength, selected]
    exact routed
  | boolean =>
    apply Eq.trans ?_ reference
    simp [RelationBody.eval, relationBody, ModelPosition.eval, entry, classify, choice, absent]
  | character =>
    apply Eq.trans ?_ reference
    simp [RelationBody.eval, relationBody, ModelPosition.eval, entry, classify, choice, absent,
      ScalarExpression.Native.fullInvalid, ScalarExpression.invalid, character]
  | string =>
    apply Eq.trans ?_ reference
    simp [RelationBody.eval, relationBody, entry, classify, choice, absent,
      ScalarExpression.Native.fullInvalid, ScalarExpression.invalid, string]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
