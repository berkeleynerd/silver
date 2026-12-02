module

public import Silver.ScalarCallConditionNativeBooleanModels

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarReadEffects SourceBridge

abbrev Leaf := Frame → Nat → ActiveFlow → NativeInput.Result

def leafProjection (origin : ReadEffects.Context) : Option ConditionReading → NativeInput.Result
  | none => NativeInput.invalid
  | some r => ⟨r.original.after, effects origin r⟩

inductive PathAssumption | valid | invalid

def PathAssumption.render : PathAssumption → List String
  | .valid => expectedTokens "(Facts with delta Path => Paths.Assume_Valid (Facts.Path))"
  | .invalid => expectedTokens "(Facts with delta Path => Paths.Assume_Invalid (Facts.Path))"

def PathAssumption.eval (facts : ActiveFlow) : PathAssumption → ActiveFlow
  | .valid => {facts with path := facts.path.assumeValid}
  | .invalid => {facts with path := facts.path.assumeInvalid}

structure PrimaryBody where
  group : ModelPosition
  whenValid : PathAssumption
  whenInvalid : PathAssumption

def primaryBody : PrimaryBody := ⟨.afterToken, .valid, .invalid⟩

def PrimaryBody.render (b : PrimaryBody) : List String :=
  expectedTokens "if Position = 0 then Invalid_Condition (Facts) else (declare After : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis); Atom : constant Input_Result := (if After /= 0 then Invalid_Input else Read_Boolean_Leaf (Text, Context, Position, Facts, Catalog, Policy, Initials)); begin (if After /= 0 then (declare Result : constant Condition_Result (Facts.Count) :=" ++
    modelRead "condition_model" b.group true ++ expectedTokens "; Close : constant Literal_Position := Take_Token (Text, Result.After, Right_Parenthesis); begin (if Close = 0 then Invalid_Condition (Facts) else (Result with delta After => Close))) elsif Atom.After /= 0 then (Facts.Count, Atom.After, Facts, Facts, Atom.Reads) elsif Context.Dynamic_First = 0 then Invalid_Condition (Facts) else (declare After_Call : constant Literal_Position := Call_After (Text, Context.Names, Position, Names.Validity_Call, Context.Scalar_Names, Context.Array_Names, (Context.Subtype_Hiding (Names.Validity_Call) or else (Context.Mask_First /= 0 and then Name_Is (Text, Context.Mask_First, Context.Mask_After, Validity_Call_Word))), Context.Boolean_Names, Context.Context_First, Context.Package_First, Context.Package_After); begin (if After_Call = 0 then Invalid_Condition (Facts) else (Count => Facts.Count, After => After_Call, Reads => Scalar_Expressions.No_Reads, When_True =>" ++
    b.whenValid.render ++ expectedTokens ", When_False =>" ++ b.whenInvalid.render ++ expectedTokens ")))))"

def PrimaryBody.eval (b : PrimaryBody) (leaf : Leaf) (nested : Relation) : Relation := fun frame p facts =>
  if p = 0 then invalid facts else
    let after := ScalarExpression.symbol frame.text p 40
    let atom := if after ≠ 0 then NativeInput.invalid else leaf frame p facts
    if after ≠ 0 then
      let result := nested frame (b.group.eval p after 0) facts
      let close := ScalarExpression.symbol frame.text result.value.after 41
      if close = 0 then invalid facts else {result with value := {result.value with after := close}}
    else if atom.after ≠ 0 then ⟨facts.count, ⟨atom.after, facts, facts⟩, atom.reads⟩
    else if !frame.context.hasArguments then invalid facts else
      let afterCall := validityAfter frame.text frame.context p
      if afterCall = 0 then invalid facts else
        ⟨facts.count, ⟨afterCall, b.whenValid.eval facts, b.whenInvalid.eval facts⟩, noReads⟩

theorem validity_effect (origin : ReadEffects.Context) (facts : ActiveFlow) (after : Nat) :
    effects origin (validityReading facts after) = noReads := by
  change unionReads noReads noReads = noReads
  exact unionReads_empty_right noReads noReads_canonical

private theorem zero_symbol (text : Source) (token : Nat) : ScalarExpression.symbol text 0 token = 0 := by
  simp [ScalarExpression.symbol, ScalarExpression.skip]

/-- The actual leaf returns one cursor/effect pair. Its successful grammar
installs the original flow in both branches. A grouped child retains both of
its own flows and all read effects; only the consumed cursor is updated. -/
theorem primary_projection {frame : Frame} (origin : ReadEffects.Context) (flags child : ConditionGrammar frame.text)
    (leaf : Leaf) (nested : Relation) (facts : ActiveFlow) {p : Nat}
    (zeroLeaf : flags.read facts 0 = none)
    (leafSource : leaf frame p facts = leafProjection origin (flags.read facts p))
    (unrefined : ∀ q r, flags.read facts q = some r → r.whenTrue = facts ∧ r.whenFalse = facts)
    (childSource : ∀ q, p < q → q ≤ frame.text.length + 1 → nested frame q facts = project origin facts (child.read facts q))
    (bound : p ≤ frame.text.length + 1) :
    primaryBody.eval leaf nested frame p facts = project origin facts
      ((conditionGroups (flags.fallback (validityPrimary frame.text frame.context)) child).read facts p) := by
  by_cases zero : p = 0
  · subst p
    simp [PrimaryBody.eval, conditionGroups, zero_symbol, ConditionGrammar.fallback, zeroLeaf, validityPrimary, project]
  · by_cases grouping : ScalarExpression.symbol frame.text p 40 ≠ 0
    · have extent := ScalarExpression.symbol_bounds bound grouping
      simp only [PrimaryBody.eval, primaryBody, ModelPosition.eval, ite_eq_right zero, ite_eq_left grouping,
        conditionGroups, ite_eq_right grouping, childSource _ extent.1 extent.2]
      cases read : child.read facts (ScalarExpression.symbol frame.text p 40) with
      | none => simp [project, invalid, invalidCondition, zero_symbol]
      | some r =>
        by_cases close : ScalarExpression.symbol frame.text r.original.after 41 = 0
        · simp [project, accepted, ConditionReading.result, close]
        · simp [project, accepted, ConditionReading.result, close, ConditionReading.grouped, Parsed.unary]
          exact (effects_grouped origin r _).symm
    · have noGroup : ScalarExpression.symbol frame.text p 40 = 0 := Classical.not_not.mp grouping
      simp only [PrimaryBody.eval, primaryBody, zero, ↓reduceIte, conditionGroups,
        noGroup, ne_eq, not_true_eq_false, ↓reduceIte, ConditionGrammar.fallback, leafSource]
      cases found : flags.read facts p with
      | some flag =>
        have span := flags.bounds bound ((flags.recognizes bound).mp found)
        have progress : flag.original.after ≠ 0 := by omega
        obtain ⟨yes, no⟩ := unrefined p flag found
        simp [leafProjection, progress, project, accepted, ConditionReading.result, yes, no]
      | none =>
        cases available : frame.context.hasArguments <;> cases call : validityAfter frame.text frame.context p with
        | zero => simp [leafProjection, NativeInput.invalid, available, zero, validityPrimary, call, project]
        | succ n => simp [leafProjection, NativeInput.invalid, available, zero, validityPrimary, call, project,
            accepted, validityReading, ConditionReading.result, inheritedCondition, PathAssumption.eval] <;>
            exact (validity_effect origin facts (n + 1)).symm

theorem reached_flags_zero {file : OriginalFile} {ctx catalog mask mode inputs indices model bodies} (facts : ActiveFlow) :
    (reachedFlags file ctx catalog mask mode inputs indices model bodies).read facts 0 = none := by
  have missing : flagKind file ctx catalog mask 0 = .missing := by
    simp [flagKind, QualifiedNames.read, QualifiedNames.skip]
  simp only [reachedFlags, checkedRelations, flagLeaves, Grammar.selected, missing, flagGrammar, emptyGrammar]
  rfl

theorem reached_flags_unrefined {file : OriginalFile} {ctx catalog mask mode inputs indices model bodies} {facts : ActiveFlow} {p r}
    (found : (reachedFlags file ctx catalog mask mode inputs indices model bodies).read facts p = some r) :
    r.whenTrue = facts ∧ r.whenFalse = facts := by
  obtain ⟨parsed, _, outcomes⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨pair, checked, result⟩ := Option.bind_eq_some_iff.mp outcomes
  obtain ⟨_, _, pairResult⟩ := Option.map_eq_some_iff.mp checked
  cases pairResult
  cases result
  exact ⟨rfl, rfl⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
