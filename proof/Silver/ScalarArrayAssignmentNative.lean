module

public import Silver.ScalarCallNativeInputMeaning
public import Silver.ScalarOutputBasicDispatch
public import Silver.ApplicationScanReads

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
open Compose Predicate ApplicationPackages PackageBindings ScalarReadEffects ScalarExpression.Native SourceBridge

/-- Both calls are parameterized by the original context, facts and catalogue.
The Integer primitive also receives the actual mask, array mode, watched
object and initializer snapshot supplied by its Ada call site. -/
structure Readers (text : Source) where
  integer : ParseContext → Nat → ActiveFlow → Visibility.Catalog → NativeInput.Policy → ArrayBindings.Initials → FullResult
  condition : ParseContext → Nat → ActiveFlow → Visibility.Catalog → ConditionResult × ReadEffect

structure Input where
  text : Source
  ctx : ParseContext
  catalog : Visibility.Catalog
  scan : ApplicationScan

def Input.target (i : Input) : Nat := arrayTarget i.text i.ctx i.scan.scan.position

def Input.item (i : Input) : ArrayBindings.Binding := ArrayBindings.binding i.ctx.arrayNames i.target

def Input.indexStart (i : Input) : Nat :=
  let first := skipAt i.text i.scan.scan.position
  fixedAfter i.text (nameAfter i.text first) "(" false

def Input.indexAt (i : Input) (r : Readers i.text) : FullResult :=
  r.integer i.ctx i.indexStart i.scan.scan.facts i.catalog {NativeInput.ordinary with mode := .noElements} []

def valueStart (text : Source) (subscript : FullResult) : Nat :=
  fixedAfter text (fixedAfter text subscript.after ")" false) ":=" false

def Input.valueAt (i : Input) (r : Readers i.text) (subscript : FullResult) : FullResult :=
  r.integer i.ctx (valueStart i.text subscript) i.scan.scan.facts i.catalog NativeInput.ordinary []

def Input.install (i : Input) (after : Nat) (indexReads valueReads : ReadEffect) : ApplicationScan :=
  let written := i.scan.withReadEffect (unionReads i.scan.readEffect (unionReads indexReads valueReads))
  {written with scan := {i.scan.scan with position := after, assigned := true}}

def targetRejected (i : Input) : Bool := decide (i.target = 0) || !i.item.mutable || i.item.isBoolean

def indexRejected (i : Input) (v : FullResult) : Bool :=
  decide (v.after = 0) || decide (v.operands = ScalarExpression.maxOperands) || !ArrayBindings.contains i.item v.bounds

def valueRejected (i : Input) (v : FullResult) : Bool :=
  decide (v.after ≤ i.scan.scan.position) || v.bounds.isEmpty ||
    decide (v.bounds.lower < i.item.componentBounds.lower) || decide (v.bounds.upper > i.item.componentBounds.upper)

inductive IntegerTree
  | target (next : IntegerTree)
  | subscript (next : IntegerTree)
  | value (next : IntegerTree)
  | store

def IntegerTree.eval (i : Input) (r : Readers i.text) (index rhs : FullResult) : IntegerTree → ApplicationScan
  | .target next => if targetRejected i then Basic.invalid i.scan else next.eval i r index rhs
  | .subscript next =>
    let actual := i.indexAt r
    if indexRejected i actual then Basic.invalid i.scan else next.eval i r actual rhs
  | .value next =>
    let actual := i.valueAt r index
    if valueRejected i actual then Basic.invalid i.scan else next.eval i r index actual
  | .store => i.install rhs.after index.reads rhs.reads

def IntegerTree.render : IntegerTree → List String
  | .target next => expectedTokens "First : constant Literal_Position := Skip_At (Text, Scan.Position);" ++
      expectedTokens "After : constant Literal_Position := Name_After (Text, First);" ++
      expectedTokens "Target : constant Array_Bindings.Binding_Count := Array_Target (Text, Context, Scan.Position);" ++
      expectedTokens "Subscript, Value : Scalar_Expressions.Expression_Result;" ++
      expectedTokens "begin" ++
      expectedTokens "if Target = 0 or else not Context.Array_Names.Items (Target).Mutable" ++
      expectedTokens "or else Context.Array_Names.Items (Target).Boolean_Elements" ++
      expectedTokens "then return Invalid_Body (Scan); end if;" ++ next.render
  | .subscript next => expectedTokens "Subscript := Read_Scalar_In_Flow (Text, Context," ++
      expectedTokens "Take_Token (Text, After, Left_Parenthesis), Scan.Facts," ++
      expectedTokens "Array_Reads => Scalar_Expressions.No_Elements, Catalog => Catalog);" ++
      expectedTokens "if Subscript.After = 0 or else Subscript.Operands = Scalar_Expressions.Max_Operands" ++
      expectedTokens "or else not Array_Bindings.Contains (Context.Array_Names.Items (Target), Subscript.Bounds)" ++
      expectedTokens "then return Invalid_Body (Scan); end if;" ++ next.render
  | .value next => expectedTokens "Value := Read_Scalar_In_Flow (Text, Context," ++
      expectedTokens "Take_Token (Text, Take_Token (Text, Subscript.After, Right_Parenthesis), Assignment)," ++
      expectedTokens "Scan.Facts, Catalog => Catalog);" ++
      expectedTokens "if Value.After <= Scan.Position or else Scalars.Is_Empty (Value.Bounds)" ++
      expectedTokens "or else Value.Bounds.Lower < Context.Array_Names.Items (Target).Component_Bounds.Lower" ++
      expectedTokens "or else Value.Bounds.Upper > Context.Array_Names.Items (Target).Component_Bounds.Upper" ++
      expectedTokens "then return Invalid_Body (Scan); end if;" ++ next.render
  | .store => expectedTokens "return (Scan with delta Position => Value.After, Assigned => True," ++
      expectedTokens "Reads => Scalar_Expressions.Union_Reads (Scan.Reads, Scalar_Expressions.Union_Reads (Subscript.Reads, Value.Reads)));" ++
      expectedTokens "end Array_Assignment_Body;"

def integerTree : IntegerTree := .target (.subscript (.value .store))

def integerRun (i : Input) (r : Readers i.text) : ApplicationScan := integerTree.eval i r fullInvalid fullInvalid

theorem integer_equation (i : Input) (r : Readers i.text) :
    let index := i.indexAt r
    let value := i.valueAt r index
    integerRun i r = if targetRejected i then Basic.invalid i.scan else if indexRejected i index then Basic.invalid i.scan
      else if valueRejected i value then Basic.invalid i.scan else i.install value.after index.reads value.reads := rfl

/-- All success guards and the entire output scan come from the two physical
reads. Both receive the incoming facts and catalogue, and the RHS begins at
the assignment token following the returned subscript's closing parenthesis. -/
theorem integer_observations {i : Input} {r : Readers i.text} (positive : (integerRun i r).scan.position ≠ 0) :
    let index := i.indexAt r
    let value := i.valueAt r index
    i.target ≠ 0 ∧ i.item.mutable = true ∧ i.item.isBoolean = false ∧
      index.after ≠ 0 ∧ index.operands ≠ ScalarExpression.maxOperands ∧ ArrayBindings.contains i.item index.bounds = true ∧
      i.scan.scan.position < value.after ∧ value.bounds.isEmpty = false ∧ i.item.componentBounds.lower ≤ value.bounds.lower ∧
      value.bounds.upper ≤ i.item.componentBounds.upper ∧ integerRun i r = i.install value.after index.reads value.reads := by
  dsimp only
  rw [integer_equation] at positive ⊢
  split at positive
  · exact False.elim (positive rfl)
  · rename_i target
    rw [ite_eq_right target]
    split at positive
    · exact False.elim (positive rfl)
    · rename_i subscript
      rw [ite_eq_right subscript]
      split at positive
      · exact False.elim (positive rfl)
      · rename_i value
        rw [ite_eq_right value]
        simp only [targetRejected, indexRejected, valueRejected, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at target subscript value
        exact ⟨target.1.1, Bool.eq_true_of_ne_false target.1.2, Bool.eq_false_iff.mpr target.2,
          subscript.1.1, subscript.1.2, Bool.eq_true_of_ne_false subscript.2,
          Nat.lt_of_not_ge value.1.1.1, Bool.eq_false_iff.mpr value.1.1.2,
          Int.le_of_not_gt value.1.2, Int.le_of_not_gt value.2, rfl⟩

def signature : List String := expectedTokens "(Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan"

def integerAspects : List String := expectedTokens "with Global => null," ++
      expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
      expectedTokens "and then Valid_Function_Catalog (Text, Catalog)" ++
      expectedTokens "and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Scan)," ++
      expectedTokens "Post => Valid_Body (Text, Context, Array_Assignment_Body'Result)" ++
      expectedTokens "and then (Array_Assignment_Body'Result.Position = 0" ++
      expectedTokens "or else Array_Assignment_Body'Result.Position > Scan.Position)"

structure IntegerChecked (tokens : List String) : Prop where
  declaration : functionHeader "array_assignment_body" ";" tokens = some (signature ++ integerAspects)
  header : functionHeader "array_assignment_body" "is" tokens = some signature
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "array_assignment_body" tokens = some integerTree.render

end Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
