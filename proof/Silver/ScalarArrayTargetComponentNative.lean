module

public import Silver.ScalarArrayAssignmentNative
public import Silver.ApplicationPackageNames

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
open Compose Predicate PackageBindings ScalarReadEffects ScalarExpression.Native SourceBridge

structure ComponentInput (Cells : Type := ArrayBindings.Initials) where
  text : Source
  ctx : ParseContext
  position : Nat
  name : QualifiedNames.Reference
  target : Nat
  facts : ActiveFlow
  catalog : Visibility.Catalog
  policy : NativeInput.Policy
  initials : Cells

def ComponentInput.opened {Cells : Type} (i : ComponentInput Cells) : Nat := fixedAfter i.text i.name.after "(" false

def ComponentInput.item {Cells : Type} (i : ComponentInput Cells) : ArrayBindings.Binding := ArrayBindings.binding i.ctx.arrayNames i.target

def ComponentInput.blocked {Cells : Type} (i : ComponentInput Cells) : Prop :=
  i.opened ≤ i.position ∨ i.item.isBoolean = false ∨
    sameName (ApplicationPackageNames.metadataText i.text) ⟨i.name.first, i.name.after⟩ i.policy.mask = true ∨
    sameName (ApplicationPackageNames.metadataText i.text) ⟨i.name.first, i.name.after⟩ ⟨i.ctx.maskFirst, i.ctx.maskAfter⟩ = true ∨
    ScalarExpression.lookup i.text i.ctx.scalarNames i.name.first i.name.after ≠ 0 ∨
    i.policy.mode = .noElements ∨ (i.policy.mode = .mutableElements ∧ i.item.mutable = false)

instance {Cells : Type} (i : ComponentInput Cells) : Decidable i.blocked := inferInstanceAs (Decidable (_ ∨ _))

abbrev ComponentInteger (Cells : Type) :=
  ParseContext → Nat → ActiveFlow → Visibility.Catalog → NativeInput.Policy → Cells → FullResult

def ComponentInput.readIndex {Cells : Type} (i : ComponentInput Cells) (integer : ComponentInteger Cells) : FullResult :=
  integer i.ctx i.opened i.facts i.catalog {i.policy with mode := .noElements} i.initials

def ComponentInput.subscript (i : ComponentInput) (r : Readers i.text) : FullResult := i.readIndex r.integer

def ComponentInput.closed {Cells : Type} (i : ComponentInput Cells) (subscript : FullResult) : Nat := fixedAfter i.text subscript.after ")" false

def ComponentInput.invalidIndex {Cells : Type} (i : ComponentInput Cells) (subscript : FullResult) : Prop :=
  i.closed subscript ≤ i.position ∨ subscript.operands = ScalarExpression.maxOperands ∨ ArrayBindings.contains i.item subscript.bounds = false

instance {Cells : Type} (i : ComponentInput Cells) (s : FullResult) : Decidable (i.invalidIndex s) := inferInstanceAs (Decidable (_ ∨ _))

inductive ComponentTree | enter (body : ComponentTree) | readIndex

def ComponentTree.render : ComponentTree → List String
  | .enter body => expectedTokens "Start : constant Literal_Position := Take_Token (Text, Name.After, Left_Parenthesis);" ++
      expectedTokens "begin" ++
      expectedTokens "if Start <= Position or else not Context.Array_Names.Items (Target).Boolean_Elements" ++
      expectedTokens "or else Packages.Same_Name (Text, (Name.First, Name.After), Policy.Mask)" ++
      expectedTokens "or else Packages.Same_Name (Text, (Name.First, Name.After), (Context.Mask_First, Context.Mask_After))" ++
      expectedTokens "or else Scalar_Expressions.Lookup (Text, Context.Scalar_Names, Name.First, Name.After) /= 0" ++
      expectedTokens "or else Policy.Array_Reads = Scalar_Expressions.No_Elements" ++
      expectedTokens "or else (Policy.Array_Reads = Scalar_Expressions.Mutable_Elements" ++
      expectedTokens "and then not Context.Array_Names.Items (Target).Mutable)" ++
      expectedTokens "then return Invalid_Input; end if;" ++ body.render
  | .readIndex => expectedTokens "declare" ++
      expectedTokens "Subscript : constant Scalar_Expressions.Expression_Result := Read_Integer_Expression" ++
      expectedTokens "(Text, Start, Context.Scalar_Names, Policy.Mask.First, Policy.Mask.After," ++
      expectedTokens "Arrays => Context.Array_Names, Initials => Initials, Elaborating => Context.Elaborating," ++
      expectedTokens "Array_Reads => Scalar_Expressions.No_Elements, Facts => Facts," ++
      expectedTokens "Declaration_Count => Context.Declaration_Count, Exec_Context => Context," ++
      expectedTokens "Catalog => Catalog, Watch => Policy.Watch);" ++
      expectedTokens "Close : constant Literal_Position := Take_Token (Text, Subscript.After, Right_Parenthesis);" ++
      expectedTokens "begin" ++
      expectedTokens "return (if Close <= Position or else Subscript.Operands = Scalar_Expressions.Max_Operands" ++
      expectedTokens "or else not Array_Bindings.Contains (Context.Array_Names.Items (Target), Subscript.Bounds)" ++
      expectedTokens "then Invalid_Input else (Close, Subscript.Reads));" ++
      expectedTokens "end;" ++
      expectedTokens "end Boolean_Component;"

/-- The selected subscript receives this invocation's entire cell pool.
The assignment reader and the condition reader instantiate its storage separately. -/
def ComponentTree.evalWith {Cells : Type} (i : ComponentInput Cells) (integer : ComponentInteger Cells) :
    ComponentTree → NativeInput.Result
  | .enter body => if i.blocked then NativeInput.invalid else body.evalWith i integer
  | .readIndex =>
    let subscript := i.readIndex integer
    if i.invalidIndex subscript then NativeInput.invalid else ⟨i.closed subscript, subscript.reads⟩

def ComponentTree.eval (i : ComponentInput) (r : Readers i.text) : ComponentTree → NativeInput.Result :=
  ComponentTree.evalWith i r.integer

def componentTree : ComponentTree := .enter .readIndex

def Input.reference (i : Input) : QualifiedNames.Reference := QualifiedNames.read i.text i.scan.scan.position

def Input.referenceTarget (i : Input) : Nat := ArrayBindings.lookup i.text i.ctx.arrayNames i.reference.first i.reference.after

def Input.componentArgs (i : Input) : ComponentInput :=
  ⟨i.text, i.ctx, i.scan.scan.position, i.reference, i.referenceTarget, i.scan.scan.facts, i.catalog, NativeInput.ordinary, []⟩

def Input.badReference (i : Input) : Prop := i.reference.after = 0 ∨ i.reference.qualifierFirst ≠ 0 ∨ i.referenceTarget = 0

instance (i : Input) : Decidable i.badReference := inferInstanceAs (Decidable (_ ∨ _))

inductive TargetTree | reference (body : TargetTree) | component

def TargetTree.render : TargetTree → List String
  | .reference body => expectedTokens "declare" ++
      expectedTokens "Name : constant Scalar_Expressions.Name_Reference := Scalar_Expressions.Read_Reference (Text, Position);" ++
      expectedTokens "Target : constant Array_Bindings.Binding_Count :=" ++
      expectedTokens "Array_Bindings.Lookup (Text, Context.Array_Names, Name.First, Name.After);" ++
      expectedTokens "begin (if Name.After = 0 or else Name.Qualifier_First /= 0 or else Target = 0 then Invalid_Input else" ++ body.render
  | .component => expectedTokens "Boolean_Component (Text, Context, Position, Name, Target, Facts, Catalog, Ordinary_Input," ++
      expectedTokens "Array_Bindings.Empty_Values))"

def TargetTree.eval (i : Input) (r : Readers i.text) : TargetTree → NativeInput.Result
  | .reference body => if i.badReference then NativeInput.invalid else body.eval i r
  | .component => componentTree.eval i.componentArgs r

def targetTree : TargetTree := .reference .component

def booleanTargetComponent (i : Input) (r : Readers i.text) : NativeInput.Result := targetTree.eval i r

private theorem bare_span {text position reference} (source : QualifiedNames.At text position reference)
    (unqualified : reference.qualifierFirst = 0) :
    reference.first = skipAt text position ∧ reference.after = nameAfter text (skipAt text position) := by
  cases source with
  | bare positive spelling _ =>
    refine ⟨rfl, ?_⟩
    change _ = QualifiedNames.nameAfter text (QualifiedNames.skip text position)
    rw [QualifiedNames.nameAfter_eq_identifier _ _ (Nat.ne_of_gt positive)]
    exact (Named.identifierEnd_complete spelling).symm
  | qualified positive _ _ _ _ => exact False.elim (Nat.ne_of_gt positive unqualified)

/-- The Boolean component call retains the original subscript record, bounds,
count, closing parenthesis and complete read effect at the same target row
selected by Array_Target. Its scalar operand uses the incoming pre-write facts. -/
theorem component_observations {i : Input} {r : Readers i.text} (success : (booleanTargetComponent i r).after ≠ 0) :
    let c := i.componentArgs
    let v := c.subscript r
    i.reference.after ≠ 0 ∧ i.reference.qualifierFirst = 0 ∧ i.referenceTarget = i.target ∧ i.target ≠ 0 ∧
      c.opened = i.indexStart ∧ c.item = i.item ∧ ¬c.blocked ∧ c.position < c.closed v ∧
      v.operands ≠ ScalarExpression.maxOperands ∧ ArrayBindings.contains c.item v.bounds = true ∧
      booleanTargetComponent i r = ⟨c.closed v, v.reads⟩ := by
  dsimp only
  change (if i.badReference then NativeInput.invalid else if i.componentArgs.blocked then NativeInput.invalid else
    if i.componentArgs.invalidIndex (i.componentArgs.subscript r) then NativeInput.invalid else _).after ≠ 0 at success
  by_cases bad : i.badReference
  · simp only [bad, ↓reduceIte] at success
    exact False.elim (success rfl)
  · by_cases blocked : i.componentArgs.blocked
    · simp only [bad, blocked, ↓reduceIte] at success
      exact False.elim (success rfl)
    · by_cases invalid : i.componentArgs.invalidIndex (i.componentArgs.subscript r)
      · simp only [bad, blocked, invalid, ↓reduceIte] at success
        exact False.elim (success rfl)
      · have parsed := bad
        simp only [Input.badReference, not_or, Classical.not_not] at parsed
        obtain ⟨first, last⟩ := bare_span (QualifiedNames.read_sound i.text i.scan.scan.position parsed.1) parsed.2.1
        change i.reference.first = skipAt i.text i.scan.scan.position at first
        change i.reference.after = nameAfter i.text (skipAt i.text i.scan.scan.position) at last
        have admissible := blocked
        simp only [ComponentInput.blocked, not_or, Classical.not_not] at admissible
        have scalar : ScalarExpression.lookup i.text i.ctx.scalarNames i.reference.first i.reference.after = 0 := admissible.2.2.2.2.1
        have same : i.referenceTarget = i.target := by
          change ArrayBindings.lookup i.text i.ctx.arrayNames i.reference.first i.reference.after = arrayTarget i.text i.ctx i.scan.scan.position
          rw [first, last] at scalar ⊢
          simp [arrayTarget, scalar]
        have span := invalid
        simp only [ComponentInput.invalidIndex, not_or] at span
        refine ⟨parsed.1, parsed.2.1, same, same ▸ parsed.2.2, ?_, ?_, blocked, Nat.lt_of_not_ge span.1, span.2.1,
          Bool.eq_true_of_ne_false span.2.2, ?_⟩
        · change fixedAfter i.text i.reference.after "(" false = _
          rw [last]; rfl
        · change ArrayBindings.binding i.ctx.arrayNames i.referenceTarget = _
          rw [same]; rfl
        · change (if i.badReference then NativeInput.invalid else if i.componentArgs.blocked then NativeInput.invalid
            else if i.componentArgs.invalidIndex (i.componentArgs.subscript r) then NativeInput.invalid else _) = _
          simp only [bad, blocked, invalid, ↓reduceIte]
          rfl

def componentSignature : List String := expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Name : Scalar_Expressions.Name_Reference;" ++
      expectedTokens "Target : Array_Bindings.Binding_Index; Facts : Scalar_Flow; Catalog : Function_Catalog;" ++
      expectedTokens "Policy : Input_Policy; Initials : Array_Bindings.Element_Array) return Input_Result"
def componentAspects : List String := expectedTokens "with Global => null," ++
      expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
      expectedTokens "and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)" ++
      expectedTokens "and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)" ++
      expectedTokens "and then Target <= Context.Array_Names.Count and then Name.Qualifier_First = 0" ++
      expectedTokens "and then Name.First > 0 and then Valid_Name_State (Text, Name.First, Name.After)" ++
      expectedTokens "and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)," ++
      expectedTokens "Post => (Runtime => (if Boolean_Component'Result.After = 0 then Boolean_Component'Result = Invalid_Input" ++
      expectedTokens "else Boolean_Component'Result.After in Position + 1 .. Text'Last + 1)," ++
      expectedTokens "Static => Valid_Result_Reads (Catalog, Policy.Watch, Boolean_Component'Result.After, Boolean_Component'Result.Reads))," ++
      expectedTokens "Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 13)"
def targetSignature : List String := expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow;" ++
      expectedTokens "Catalog : Function_Catalog) return Input_Result"
def targetAspects : List String := expectedTokens "with Global => null," ++
      expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
      expectedTokens "and then Position <= Text'Last + 1 and then Valid_Context (Text, Context)" ++
      expectedTokens "and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)," ++
      expectedTokens "Post => (Runtime => (if Boolean_Target_Component'Result.After = 0 then" ++
      expectedTokens "Boolean_Target_Component'Result = Invalid_Input" ++
      expectedTokens "else Boolean_Target_Component'Result.After in Position + 1 .. Text'Last + 1)," ++
      expectedTokens "Static => Valid_Result_Reads (Catalog, No_Watched_Object," ++
      expectedTokens "Boolean_Target_Component'Result.After, Boolean_Target_Component'Result.Reads))"

structure ComponentChecked (tokens : List String) : Prop where
  declaration : functionHeader "boolean_component" ";" tokens = some (componentSignature ++ componentAspects)
  header : functionHeader "boolean_component" "is" tokens = some componentSignature
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_component" tokens = some componentTree.render

structure TargetChecked (tokens : List String) : Prop where
  declaration : functionHeader "boolean_target_component" ";" tokens = some (targetSignature ++ targetAspects)
  header : functionHeader "boolean_target_component" "is" tokens = some targetSignature
  body : expressionDeclaration "boolean_target_component" tokens = some (targetTree.render, [])

end Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
