module

public import Silver.ScalarCallConditionNativePrimary
public import Silver.ScalarInitializerLengthRelations
public import Silver.ScalarOutputTextLoop

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarReadEffects SourceBridge
open ScalarExpression.Native (FullResult fullInvalid)

inductive Operand | integer | boolean | string | character
  deriving DecidableEq

def Operand.kind : Operand → RelationKind
  | .integer => .integer | .boolean => .boolean | .string => .string | .character => .character

structure RelationCalls where
  classify : Frame → Nat → Operand
  integer : Frame → Nat → ActiveFlow → FullResult
  scalarCondition : Frame → Nat → Nat → ActiveFlow → FullResult → FullResult → Comparison → Result
  character : Relation
  string : Frame → Nat → ActiveFlow → NativeText.Result

/-- Both length comparison outcomes act on the entry path, with distinct truth
arguments. The original implementation takes no scalar or expression effects. -/
structure LengthBody where
  whenTrue : Bool
  whenFalse : Bool

def lengthBody : LengthBody := ⟨true, false⟩

def lengthFlowTokens (truth : Bool) : List String :=
  expectedTokens "(Facts with delta Path => Paths.Refine_Bounds (Facts.Path, Operator.Operator, Left_Length.Value, Right_Length.Value," ++
    [if truth then "true" else "false", ")", ")"]

def LengthBody.render (b : LengthBody) : List String :=
  expectedTokens "(declare Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left_Length.After); Right_Length : constant Length_Result := Length_At (Text, Context, Operator.After, True); begin (if Right_Length.After <= Position then Invalid_Condition (Facts) else (Count => Facts.Count, After => Right_Length.After, Reads => Scalar_Expressions.No_Reads, When_True =>" ++
    lengthFlowTokens b.whenTrue ++ expectedTokens ", When_False =>" ++ lengthFlowTokens b.whenFalse ++ [")", ")", ")"]

def LengthBody.eval (b : LengthBody) (frame : Frame) (p : Nat) (facts : ActiveFlow) (left : LengthResult) : Result :=
  let op := comparisonAt frame.text left.after
  let right := lengthAt frame.text frame.context op.after true
  if right.after ≤ p then invalid facts else
    ⟨facts.count, ⟨right.after, refineFlowBounds facts op.operator left.value right.value b.whenTrue,
      refineFlowBounds facts op.operator left.value right.value b.whenFalse⟩, noReads⟩

inductive TextPath | equal | entry

def TextPath.render : TextPath → List String
  | .equal => ["equal_facts"] | .entry => ["facts", ".", "path"]

def TextPath.eval (facts : ActiveFlow) (overlap : PathFacts.Context) : TextPath → PathFacts.Context
  | .equal => overlap | .entry => facts.path

structure TextOutcome where
  onEqual : TextPath
  onUnequal : TextPath

def TextOutcome.render (o : TextOutcome) : List String :=
  expectedTokens "(Facts with delta Path => (if Operator.Operator = Paths.Equal then" ++ o.onEqual.render ++
    ["else"] ++ o.onUnequal.render ++ [")", ")"]

def TextOutcome.eval (o : TextOutcome) (facts : ActiveFlow) (op : Comparison) (overlap : PathFacts.Context) : ActiveFlow :=
  {facts with path := (if op = .eq then o.onEqual else o.onUnequal).eval facts overlap}

structure StringRelationBody where
  left : ModelPosition
  right : ModelPosition
  reads : UnionBody
  whenTrue : TextOutcome
  whenFalse : TextOutcome

def stringBody : StringRelationBody := ⟨.entry, .afterComparison, modelUnionBody, ⟨.equal, .entry⟩, ⟨.entry, .equal⟩⟩

def dottedReads (u : UnionBody) : List String :=
  expectedTokens "Scalar_Expressions.Union_Reads (" ++ u.first.render ++ expectedTokens ".Reads," ++ u.second.render ++ expectedTokens ".Reads)"

def StringRelationBody.render (b : StringRelationBody) : List String :=
  expectedTokens "(declare Left : constant Expression_Result :=" ++ modelRead "read_string_in_flow" b.left true ++
    expectedTokens "; begin (if Left.After /= 0 then (declare Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left.After); begin (if Operator.After = 0 or else Operator.Operator not in Paths.Equal | Paths.Unequal then Invalid_Condition (Facts) else (declare Right : constant Expression_Result :=" ++
    modelRead "read_string_in_flow" b.right true ++ expectedTokens "; begin (if Right.After <= Position or else not (Left.Named_Seen or else Right.Named_Seen) or else not Length_Intervals.Fits (Facts.Path, Summary_Of (Left)) or else not Length_Intervals.Fits (Facts.Path, Summary_Of (Right)) then Invalid_Condition (Facts) else (declare Equal_Facts : constant Paths.Context := Length_Intervals.Refine_Equal (Facts.Path, Summary_Of (Left), Summary_Of (Right)); begin (Count => Facts.Count, After => Right.After, Reads =>" ++
    dottedReads b.reads ++ expectedTokens ", When_True =>" ++ b.whenTrue.render ++ expectedTokens ", When_False =>" ++
    b.whenFalse.render ++ expectedTokens ")))))) else Invalid_Condition (Facts)))"

def StringRelationBody.eval (b : StringRelationBody) (reader : Frame → Nat → ActiveFlow → NativeText.Result) : Relation :=
  fun frame p facts =>
    let left := reader frame (b.left.eval p 0 0) facts
    if left.after = 0 then invalid facts else
      let op := comparisonAt frame.text left.after
      if op.after = 0 ∨ (op.operator ≠ .eq ∧ op.operator ≠ .ne) then invalid facts else
        let right := reader frame (b.right.eval p 0 op.after) facts
        let l := summaryOf left.toExpressionResult
        let r := summaryOf right.toExpressionResult
        if right.after ≤ p ∨ !(left.namedSeen || right.namedSeen) ∨ !fitsLengthSummary facts.path l ∨ !fitsLengthSummary facts.path r then invalid facts else
          let overlap := refineLengthOverlap facts.path l r
          ⟨facts.count, ⟨right.after, b.whenTrue.eval facts op.operator overlap, b.whenFalse.eval facts op.operator overlap⟩,
            b.reads.eval left.reads right.reads⟩

structure RelationBody where
  left : ModelPosition
  right : ModelPosition
  boolean : ModelPosition
  character : ModelPosition
  length : LengthBody
  string : StringRelationBody

def relationBody : RelationBody := ⟨.entry, .afterComparison, .entry, .entry, lengthBody, stringBody⟩

def scalarReadTokens (position : ModelPosition) : List String :=
  expectedTokens "Read_Scalar_In_Flow (Text, Context," ++ position.render ++ expectedTokens ", Facts, Initials => Initials, Mask_First => Policy.Mask.First, Mask_After => Policy.Mask.After, Array_Reads => Policy.Array_Reads, Catalog => Catalog, Watch => Policy.Watch)"

def RelationBody.render (b : RelationBody) : List String :=
  expectedTokens "if Position = 0 then Invalid_Condition (Facts) else (declare Choice : constant Relation_Operand := Relation_Operand_At (Text, Context, Position, Catalog => Catalog, Policy => Policy); Left_Length : constant Length_Result := Length_At (Text, Context, Position, False); Left_Scalar : constant Scalar_Expressions.Expression_Result := (if Choice /= Integer_Operand or else Left_Length.After /= 0 then Scalar_Expressions.Invalid else" ++
    scalarReadTokens b.left ++ expectedTokens "); begin (if Choice = Boolean_Operand and then Left_Length.After = 0 then" ++
    modelRead "boolean_relation_model" b.boolean false ++ expectedTokens "elsif Left_Length.After /= 0 then" ++
    b.length.render ++ expectedTokens "elsif Left_Scalar.After /= 0 then (declare Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left_Scalar.After); Right_Scalar : constant Scalar_Expressions.Expression_Result := (if Operator.After = 0 then Scalar_Expressions.Invalid else" ++
    scalarReadTokens b.right ++ expectedTokens "); begin (if Right_Scalar.After <= Position then Invalid_Condition (Facts) else Scalar_Condition (Text, Context, Position, Operator.After, Facts, Left_Scalar, Right_Scalar, Operator.Operator))) elsif Choice = Integer_Operand or else Context.Pure then Invalid_Condition (Facts) elsif Choice = Character_Operand then" ++
    modelRead "character_condition" b.character false ++ ["else"] ++ b.string.render ++ [")", ")"]

def RelationBody.eval (b : RelationBody) (calls : RelationCalls) (boolean : Relation) : Relation := fun frame p facts =>
  if p = 0 then invalid facts else
    let choice := calls.classify frame p
    let length := lengthAt frame.text frame.context p false
    let left := if choice ≠ .integer ∨ length.after ≠ 0 then fullInvalid else calls.integer frame (b.left.eval p 0 0) facts
    if choice = .boolean ∧ length.after = 0 then boolean frame (b.boolean.eval p 0 0) facts
    else if length.after ≠ 0 then b.length.eval frame p facts length
    else if left.after ≠ 0 then
      let op := comparisonAt frame.text left.after
      let right := if op.after = 0 then fullInvalid else calls.integer frame (b.right.eval p 0 op.after) facts
      if right.after ≤ p then invalid facts else calls.scalarCondition frame p op.after facts left right op.operator
    else if choice = .integer ∨ frame.context.pure then invalid facts
    else if choice = .character then calls.character frame (b.character.eval p 0 0) facts
    else b.string.eval calls.string frame p facts

private theorem length_pair (origin : ReadEffects.Context) (facts : ActiveFlow) (p name : Nat)
    (operand : LengthOperand) (op : Comparison) (left right : LengthResult) (entry : p ≠ 0) (selected : left.after ≠ 0) :
    (if right.after ≤ p then invalid facts else
      ⟨facts.count, ⟨right.after, refineFlowBounds facts op left.value right.value true,
        refineFlowBounds facts op left.value right.value false⟩, noReads⟩) =
    project origin facts (if p ≠ 0 ∧ left.after ≠ 0 ∧ p < right.after then
      some (Initializers.lengthReading facts op name operand left right) else none) := by
  by_cases bad : right.after ≤ p
  · have reject : ¬(p ≠ 0 ∧ left.after ≠ 0 ∧ p < right.after) := fun h => (Nat.not_lt.mpr bad) h.2.2
    rw [ite_eq_left bad, ite_eq_right reject]
    rfl
  · have keep : p ≠ 0 ∧ left.after ≠ 0 ∧ p < right.after := ⟨entry, selected, Nat.lt_of_not_ge bad⟩
    rw [ite_eq_right bad, ite_eq_left keep]
    exact congrArg (fun reads => (⟨facts.count, ⟨right.after, refineFlowBounds facts op left.value right.value true,
        refineFlowBounds facts op left.value right.value false⟩, reads⟩ : Result))
      (unionReads_empty_right noReads noReads_canonical).symm

/-- Length_At is evaluated at both native positions even when the comparison
was absent. A zero right cursor then fails the original progress test. -/
theorem length_projection {frame : Frame} (origin : ReadEffects.Context) (facts : ActiveFlow) (p : Nat)
    (entry : p ≠ 0) (selected : (lengthAt frame.text frame.context p false).after ≠ 0) :
    lengthBody.eval frame p facts (lengthAt frame.text frame.context p false) = project origin facts
      ((Initializers.initializerLengths frame.text frame.context).read facts p) := by
  let left := lengthAt frame.text frame.context p false
  let op := comparisonAt frame.text left.after
  exact length_pair origin facts p (Initializers.lengthName frame.text frame.context p)
    (Initializers.lengthOperand frame.text frame.context op.after true) op.operator left
    (lengthAt frame.text frame.context op.after true) entry selected

structure RelationModelsChecked (tokens : List String) extends BooleanModelsChecked tokens where
  operands : typeDeclaration "relation_operand" tokens = some (expectedTokens "(Integer_Operand, Boolean_Operand, String_Operand, Character_Operand)")
  primary : Source.expressionBody "primary_model" tokens = some primaryBody.render
  relation : Source.expressionBody "relation_model" tokens = some relationBody.render

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
