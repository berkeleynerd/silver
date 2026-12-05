module

public import Silver.ScalarArrayTargetComponentNative

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
open Compose Predicate ApplicationPackages PackageBindings ScalarReadEffects ScalarExpression.Native SourceBridge

/-- The executable reads the condition into Value. The ghost expression reads
the corresponding Condition_Model at the same assignment token. -/
inductive BooleanForm | executable | model

def Input.conditionAt (i : Input) (r : Readers i.text) (component : NativeInput.Result) :
    ConditionResult × ReadEffect :=
  r.condition i.ctx (fixedAfter i.text component.after ":=" false) i.scan.scan.facts i.catalog

def booleanRejected (i : Input) (target : Nat) (component : NativeInput.Result) (value : ConditionResult) : Prop :=
  target = 0 ∨ (ArrayBindings.binding i.ctx.arrayNames target).isBoolean = false ∨
    (ArrayBindings.binding i.ctx.arrayNames target).mutable = false ∨ component.after = 0 ∨
    value.after ≤ i.scan.scan.position

instance (i : Input) (t : Nat) (c : NativeInput.Result) (v : ConditionResult) :
    Decidable (booleanRejected i t c v) := inferInstanceAs (Decidable (_ ∨ _))

inductive BooleanTree
  | target (next : BooleanTree)
  | component (next : BooleanTree)
  | value (next : BooleanTree)
  | guard (next : BooleanTree)
  | store

def BooleanTree.render (form : BooleanForm) : BooleanTree → List String
  | .target next => (match form with
      | .executable => expectedTokens "Target : constant Array_Bindings.Binding_Count := Array_Target (Text, Context, Scan.Position);" | .model => expectedTokens "declare Target : constant Array_Bindings.Binding_Count := Array_Target (Text, Context, Scan.Position);") ++ next.render form
  | .component next => expectedTokens "Component : constant Input_Result := Boolean_Target_Component (Text, Context, Scan.Position, Scan.Facts, Catalog);" ++ next.render form
  | .value next => (match form with
      | .executable => expectedTokens "Value : Condition_Result (Scan.Count);" ++
      expectedTokens "begin" ++
      expectedTokens "Read_Condition_Into" ++
      expectedTokens "(Text, Context, Take_Token (Text, Component.After, Assignment), Scan.Facts, Value, Catalog => Catalog);" | .model => expectedTokens "Value : constant Condition_Result (Scan.Count) := Condition_Model" ++
      expectedTokens "(Text, Context, Take_Token (Text, Component.After, Assignment), Scan.Facts, Catalog => Catalog);" ++
      expectedTokens "begin") ++ next.render form
  | .guard next => (match form with
      | .executable => expectedTokens "if Target = 0 or else not Context.Array_Names.Items (Target).Boolean_Elements" ++
      expectedTokens "or else not Context.Array_Names.Items (Target).Mutable or else Component.After = 0" ++
      expectedTokens "or else Value.After <= Scan.Position then return Invalid_Body (Scan); end if;" | .model => expectedTokens "(if Target = 0 or else not Context.Array_Names.Items (Target).Boolean_Elements" ++
      expectedTokens "or else not Context.Array_Names.Items (Target).Mutable or else Component.After = 0" ++
      expectedTokens "or else Value.After <= Scan.Position then Invalid_Body_Model (Scan)") ++ next.render form
  | .store => match form with
      | .executable => expectedTokens "return (Scan with delta Position => Value.After, Assigned => True," ++
      expectedTokens "Reads => Scalar_Expressions.Union_Reads (Scan.Reads, Scalar_Expressions.Union_Reads (Component.Reads, Value.Reads)));" ++
      expectedTokens "end Boolean_Array_Assignment_Body;" | .model => expectedTokens "else (Scan with delta Position => Value.After, Assigned => True," ++
      expectedTokens "Reads => Scalar_Expressions.Union_Reads (Scan.Reads, Scalar_Expressions.Union_Reads (Component.Reads, Value.Reads))))"

def BooleanTree.eval (i : Input) (r : Readers i.text) (target : Nat) (component : NativeInput.Result)
    (value : ConditionResult × ReadEffect) : BooleanTree → ApplicationScan
  | .target next => next.eval i r i.target component value
  | .component next => next.eval i r target (booleanTargetComponent i r) value
  | .value next => next.eval i r target component (i.conditionAt r component)
  | .guard next => if booleanRejected i target component value.1 then Basic.invalid i.scan else next.eval i r target component value
  | .store => i.install value.1.after component.reads value.2

def booleanTree : BooleanTree := .target (.component (.value (.guard .store)))

def booleanRun (i : Input) (r : Readers i.text) : ApplicationScan :=
  booleanTree.eval i r 0 NativeInput.invalid (invalidCondition i.scan.scan.facts, noReads)

theorem boolean_equation (i : Input) (r : Readers i.text) :
    let c := booleanTargetComponent i r
    let v := i.conditionAt r c
    booleanRun i r = if booleanRejected i i.target c v.1 then Basic.invalid i.scan else i.install v.1.after c.reads v.2 := rfl

theorem component_projection {i : Input} {r : Readers i.text} (success : (booleanTargetComponent i r).after ≠ 0) :
    let index := i.indexAt r
    index.after ≠ 0 ∧ index.operands ≠ ScalarExpression.maxOperands ∧ ArrayBindings.contains i.item index.bounds = true ∧
      booleanTargetComponent i r = ⟨fixedAfter i.text index.after ")" false, index.reads⟩ := by
  dsimp only
  obtain ⟨_, _, _, _, opened, item, _, later, budget, contains, returned⟩ := component_observations success
  have subscript : i.componentArgs.subscript r = i.indexAt r := by
    exact congrArg (fun p => r.integer i.ctx p i.scan.scan.facts i.catalog {NativeInput.ordinary with mode := .noElements} []) opened
  change i.scan.scan.position < fixedAfter i.text (i.componentArgs.subscript r).after ")" false at later
  change booleanTargetComponent i r = ⟨fixedAfter i.text (i.componentArgs.subscript r).after ")" false,
    (i.componentArgs.subscript r).reads⟩ at returned
  rw [subscript] at later budget returned
  rw [item, subscript] at contains
  exact ⟨fixedAfter_nonzero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) later)), budget, contains, returned⟩

/-- The complete scan returned by the Boolean helper uses the subscript and
RHS at their original positions, with all three state-read sets. -/
theorem boolean_observations {i : Input} {r : Readers i.text} (positive : (booleanRun i r).scan.position ≠ 0) :
    let index := i.indexAt r
    let value := r.condition i.ctx (valueStart i.text index) i.scan.scan.facts i.catalog
    i.target ≠ 0 ∧ i.item.isBoolean = true ∧ i.item.mutable = true ∧ index.after ≠ 0 ∧
      index.operands ≠ ScalarExpression.maxOperands ∧ ArrayBindings.contains i.item index.bounds = true ∧
      i.scan.scan.position < value.1.after ∧ booleanRun i r = i.install value.1.after index.reads value.2 := by
  dsimp only
  rw [boolean_equation] at positive ⊢
  split at positive
  · exact False.elim (positive rfl)
  · rename_i accepted
    rw [ite_eq_right accepted]
    simp only [booleanRejected, not_or] at accepted
    obtain ⟨index, budget, contains, component⟩ := component_projection accepted.2.2.2.1
    have later := Nat.lt_of_not_ge accepted.2.2.2.2
    rw [component] at later ⊢
    exact ⟨accepted.1, Bool.eq_true_of_ne_false accepted.2.1, Bool.eq_true_of_ne_false accepted.2.2.1,
      index, budget, contains, later, rfl⟩

def booleanAspects : List String := expectedTokens "with Global => null," ++
      expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
      expectedTokens "and then Valid_Function_Catalog (Text, Catalog)" ++
      expectedTokens "and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan)," ++
      expectedTokens "Post => (Runtime => Valid_Body (Text, Context, Boolean_Array_Assignment_Body'Result)" ++
      expectedTokens "and then (Boolean_Array_Assignment_Body'Result.Position = 0" ++
      expectedTokens "or else Boolean_Array_Assignment_Body'Result.Position > Scan.Position)," ++
      expectedTokens "Static => Boolean_Array_Assignment_Body'Result = Boolean_Array_Assignment_Model (Text, Context, Scan, Catalog))"
def modelAspects : List String := expectedTokens "with Ghost => Static, Global => null," ++
      expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
      expectedTokens "and then Valid_Function_Catalog (Text, Catalog)" ++
      expectedTokens "and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan)," ++
      expectedTokens "Post => Valid_Body (Text, Context, Boolean_Array_Assignment_Model'Result)" ++
      expectedTokens "and then (Boolean_Array_Assignment_Model'Result.Position = 0" ++
      expectedTokens "or else Boolean_Array_Assignment_Model'Result.Position > Scan.Position)"

structure BooleanChecked (tokens : List String) : Prop where
  declaration : functionHeader "boolean_array_assignment_body" ";" tokens = some (signature ++ booleanAspects)
  header : functionHeader "boolean_array_assignment_body" "is" tokens = some signature
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_array_assignment_body" tokens =
    some (booleanTree.render .executable)
  modelDeclaration : functionHeader "boolean_array_assignment_model" ";" tokens = some (signature ++ modelAspects)
  modelHeader : functionHeader "boolean_array_assignment_model" "is" tokens = some signature
  modelBody : expressionDeclaration "boolean_array_assignment_model" tokens = some (booleanTree.render .model, [])

end Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
