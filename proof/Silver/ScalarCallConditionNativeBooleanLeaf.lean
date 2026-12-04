module

public import Silver.ScalarArrayTargetComponentNative
public import Silver.ScalarCallConditionNativePrimary
public import Silver.ScalarOutputUserCall

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate PackageBindings ScalarReadEffects SourceBridge ScalarExpression.Native

structure BooleanLeafCalls where
  integer : Source → ArrayWriteNative.ComponentInteger ArrayBindings.InitializerCells.Storage
  user : Frame → Nat → ActiveFlow → FunctionBindings.ScalarKind → FullResult

inductive BooleanLeafTree
  | mask (next : BooleanLeafTree)
  | objects (fallback : BooleanLeafTree)
  | user

def booleanLeaf : BooleanLeafTree := .mask (.objects .user)

def BooleanLeafTree.render : BooleanLeafTree → List String
  | .mask next =>
    expectedTokens "Name : constant Scalar_Expressions.Name_Reference := Scalar_Expressions.Read_Reference (Text, Position); Head : constant Packages.Name_Span := (if Name.Qualifier_First = 0 then (Name.First, Name.After) else (Name.Qualifier_First, Name.Qualifier_After)); Flag : Boolean_Count; Target : Array_Bindings.Binding_Count; begin if Name.After = 0 or else Packages.Same_Name (Text, Head, Policy.Mask) or else Packages.Same_Name (Text, Head, (Context.Mask_First, Context.Mask_After)) then return Invalid_Input; end if;" ++ next.render
  | .objects fallback =>
    expectedTokens "if Boolean_Atom_After (Text, Context, Position) /= 0 then Flag := Lookup_Boolean (Text, Context.Boolean_Names, Name.First, Name.After, Name.Qualifier_First, Name.Qualifier_After); if Flag = 0 then return (Name.After, Scalar_Expressions.No_Reads); end if; return (Name.After, Binding_Read (Catalog, Policy.Watch, (Context.Boolean_Names.Items (Flag).First, Context.Boolean_Names.Items (Flag).After), Functions.Boolean_Kind, Name.Qualifier_First /= 0)); elsif Name.Qualifier_First = 0 then Target := Array_Bindings.Lookup (Text, Context.Array_Names, Name.First, Name.After); if Target /= 0 then return Boolean_Component (Text, Context, Position, Name, Target, Facts, Catalog, Policy, Initials); end if; end if;" ++ fallback.render
  | .user =>
    expectedTokens "if Catalog.Role = No_User_Calls then return Invalid_Input; end if; declare Value : constant Scalar_Expressions.Expression_Result := Read_User_Call (Text, Context, Position, Facts, Catalog, Functions.Boolean_Kind, Policy, Initials); begin return (if Value.After = 0 then Invalid_Input else (Value.After, Value.Reads)); end; end Read_Boolean_Leaf;"

def booleanHead (name : QualifiedNames.Reference) : NameSpan :=
  if name.qualifierFirst = 0 then ⟨name.first, name.after⟩ else ⟨name.qualifierFirst, name.qualifierAfter⟩

def booleanBinding (frame : Frame) (name : QualifiedNames.Reference) : NativeInput.Result :=
  let flag := BooleanBindings.lookup frame.text frame.context.booleanNames name.first name.after name.qualifierFirst name.qualifierAfter
  if flag = 0 then ⟨name.after, noReads⟩ else
    let row := BooleanBindings.binding frame.context.booleanNames flag
    ⟨name.after, ReadEffects.bindingRead ⟨frame.context, frame.catalog, frame.policy.watch⟩
      ⟨row.first, row.after⟩ .boolean (decide (name.qualifierFirst ≠ 0))⟩

def booleanComponentResult (calls : BooleanLeafCalls) (frame : Frame) (p : Nat) (facts : ActiveFlow)
    (name : QualifiedNames.Reference) (target : Nat) : NativeInput.Result :=
  ArrayWriteNative.componentTree.evalWith
    ⟨frame.text, frame.context, p, name, target, facts, frame.catalog, frame.policy, frame.initials⟩
    (calls.integer frame.text)

/-- The physical operand subtype bounds the recursive result. With a valid
close and contained interval, its equality guard and the grammar's reserved
prefix slot decide the same cases. -/
theorem component_index_budget {cells : Type} (i : ArrayWriteNative.ComponentInput cells) (subscript : FullResult)
    (bounded : subscript.operands ≤ ScalarExpression.maxOperands)
    (closed : i.position < i.closed subscript) (fits : ArrayBindings.contains i.item subscript.bounds = true) :
    ¬ i.invalidIndex subscript ↔ subscript.operands + 1 ≤ ScalarExpression.maxOperands := by
  simp only [ArrayWriteNative.ComponentInput.invalidIndex, Nat.not_le.mpr closed, false_or, fits,
    Bool.true_eq_false, or_false]
  omega

def booleanUserResult (calls : BooleanLeafCalls) (frame : Frame) (p : Nat) (facts : ActiveFlow) : NativeInput.Result :=
  let value := calls.user frame p facts .boolean
  if value.after = 0 then NativeInput.invalid else ⟨value.after, value.reads⟩

def BooleanLeafTree.eval (calls : BooleanLeafCalls) (frame : Frame) (p : Nat) (facts : ActiveFlow) :
    BooleanLeafTree → NativeInput.Result
  | .mask next =>
    let name := QualifiedNames.read frame.text p
    let source := ApplicationPackageNames.metadataText frame.text
    if name.after = 0 ∨ sameName source (booleanHead name) frame.policy.mask ∨
        sameName source (booleanHead name) ⟨frame.context.maskFirst, frame.context.maskAfter⟩ then NativeInput.invalid
    else next.eval calls frame p facts
  | .objects fallback =>
    let name := QualifiedNames.read frame.text p
    if booleanAtomAfter frame.text frame.context p ≠ 0 then booleanBinding frame name
    else
      let target := ArrayBindings.lookup frame.text frame.context.arrayNames name.first name.after
      if name.qualifierFirst = 0 ∧ target ≠ 0 then booleanComponentResult calls frame p facts name target
      else fallback.eval calls frame p facts
  | .user =>
    if frame.catalog.role = .noUserCalls then NativeInput.invalid else booleanUserResult calls frame p facts

def booleanLeafHeader := expectedTokens
  "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Catalog : Function_Catalog; Policy : Input_Policy; Initials : Array_Bindings.Element_Array) return Input_Result"

def booleanLeafSpec := booleanLeafHeader ++ expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After), Post => (Runtime => (if Read_Boolean_Leaf'Result.After = 0 then Read_Boolean_Leaf'Result = Invalid_Input else Read_Boolean_Leaf'Result.After in Position + 1 .. Text'Last + 1), Static => Valid_Result_Reads (Catalog, Policy.Watch, Read_Boolean_Leaf'Result.After, Read_Boolean_Leaf'Result.Reads)), Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 14)"

structure BooleanLeafChecked (tokens : List String) : Prop extends ArrayWriteNative.ComponentChecked tokens where
  leafDeclaration : functionHeader "read_boolean_leaf" ";" tokens = some booleanLeafSpec
  leafImplementation : functionHeader "read_boolean_leaf" "is" tokens = some booleanLeafHeader
  leafBody : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_boolean_leaf" tokens = some booleanLeaf.render

/-- A selected array can fail its own reader; the source returns that failure
without trying a visible function. Both head masks apply before all three branches. -/
theorem boolean_leaf_route (calls : BooleanLeafCalls) (file : OriginalFile) (ctx : ParseContext)
    (cells : ArrayBindings.InitializerCells.Storage) (catalog : Visibility.Catalog) (policy : NativeInput.Policy)
    (p : Nat) (facts : ActiveFlow) :
    let frame : Frame := ⟨file.prefixBytes, ctx, cells, catalog, policy⟩
    let name := QualifiedNames.read file.prefixBytes p
    booleanLeaf.eval calls frame p facts =
      match flagKind file ctx catalog policy.mask p with
      | .missing => NativeInput.invalid
      | .object => booleanBinding frame name
      | .component => booleanComponentResult calls frame p facts name (arrayIndex file.prefixBytes ctx.arrayTable name)
      | .function => booleanUserResult calls frame p facts := by
  simp only [booleanLeaf, BooleanLeafTree.eval, flagKind, booleanHead, arrayIndex, ParseContext.arrayTable,
    ApplicationPackageNames.metadataText, OriginalFile.text]
  repeat' split
  all_goals simp_all

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
