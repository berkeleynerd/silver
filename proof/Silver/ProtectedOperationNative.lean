module

public import Silver.ProtectedOperationResolution
public import Silver.ScalarCallFunctionHeadNative
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Resolution.Native
open PackageBindings ScalarFunctions.Visibility
open SourceBridge (expectedTokens)

/-- These are the two distinct equality tests performed at a three-part
Main reference. Keeping their left and right operands explicit distinguishes
the application package from the singleton it owns. -/
inductive NameExpr
  | firstName | second | packageName | objectName

def NameExpr.render : NameExpr → List String
  | .firstName => ["prefix"]
  | .second => ["member"]
  | .packageName => expectedTokens "(Catalog.Library_Info.Name_First, Catalog.Library_Info.Name_After)"
  | .objectName => expectedTokens "Catalog.Library_Info.Protected_Object"

def NameExpr.eval (scope : Scope) (ref : QualifiedNames.Reference) : NameExpr → NameSpan
  | .firstName => qualifier ref
  | .second => ScalarFunctions.Visibility.member ref
  | .objectName => scope.library.protectedObject
  | .packageName => ⟨scope.library.nameFirst, scope.library.nameAfter⟩

structure NameTest where
  left : NameExpr
  right : NameExpr

def NameTest.render (t : NameTest) : List String :=
  expectedTokens "not Packages.Same_Name (Text," ++ t.left.render ++ [","] ++ t.right.render ++ [")"]

def NameTest.fails (t : NameTest) (scope : Scope) (text : Text) (ref : QualifiedNames.Reference) : Bool :=
  !sameName text (t.left.eval scope ref) (t.right.eval scope ref)

inductive Limit
  | completed | protectedCount

def Limit.render : Limit → List String
  | .completed => expectedTokens "Catalog.Library_Info.Completed"
  | .protectedCount => expectedTokens "Catalog.Library_Info.Protected_Routine_Count"

def Limit.eval (scope : Scope) : Limit → Nat
  | .completed => scope.library.completed
  | .protectedCount => scope.library.protectedRoutineCount

structure Reader where
  mainTests : List NameTest
  packageTest : NameTest
  leftLimit : Limit
  rightLimit : Limit

def reader : Reader :=
  ⟨[⟨.firstName, .packageName⟩, ⟨.second, .objectName⟩], ⟨.firstName, .objectName⟩, .completed, .protectedCount⟩

def Reader.render (tree : Reader) : List String :=
  expectedTokens "Ref : Scalar_Expressions.Name_Reference; Prefix, Member : Packages.Name_Span; begin" ++
  expectedTokens "if not Catalog.Allows_Protected_Calls or else Catalog.Role not in Main_Unit | Package_Routine or else Catalog.Library_Info.Protected_Object = Packages.No_Name then return No_Protected_Reference; end if;" ++
  expectedTokens "Ref := Scalar_Expressions.Read_Reference (Text, Position); Prefix := (Ref.Qualifier_First, Ref.Qualifier_After); Member := (Ref.First, Ref.After);" ++
  expectedTokens "if Ref.After = 0 or else Head_Hidden (Text, Context, Catalog, Prefix, Packages.No_Name) then return No_Protected_Reference; elsif Catalog.Role = Main_Unit then if" ++
  ((tree.mainTests.map NameTest.render).intersperse ["or", "else"]).flatten ++
  expectedTokens "then return No_Protected_Reference; end if; Member.First := Skip_At (Text, Take_Token (Text, Ref.After, Dot)); Member.After := Name_After (Text, Member.First); elsif" ++
  tree.packageTest.render ++
  expectedTokens "then return No_Protected_Reference; end if; if Member.After <= Position then return No_Protected_Reference; end if; for I in 1 .. Packages.Routine_Count_Type'Min (" ++
  tree.leftLimit.render ++ [","] ++ tree.rightLimit.render ++
  expectedTokens ") loop if Catalog.Library_Info.Routines (I).Kind = Kind and then Packages.Same_Name (Text, Member, Catalog.Library_Info.Routines (I).Spec_Name) then return (I, Member.After); end if; end loop; return No_Protected_Reference; end Protected_Operation_At;"

def Reader.name (tree : Reader) (scope : Scope) (text : Text) (ctx : Predicate.ParseContext)
    (position : Nat) : Option NameSpan :=
  let cat := scope
  if !scope.allowsProtectedCalls || (cat.role != .main && cat.role != .packageRoutine) || scope.library.protectedObject == {} then none
  else
    let ref := QualifiedNames.read text.bytes position
    if ref.after = 0 ∨ hidden text ctx cat (qualifier ref) {} = true then none
    else if cat.role = .main then
      if tree.mainTests.any (fun t => t.fails scope text ref) then none else some (thirdMember text.bytes ref.after)
    else if tree.packageTest.fails scope text ref then none else some (ScalarFunctions.Visibility.member ref)

def Reader.eval (tree : Reader) (scope : Scope) (text : Text) (ctx : Predicate.ParseContext)
    (position : Nat) (kind : RoutineKind) : Option (Nat × Nat) := do
  let selected ← tree.name scope text ctx position
  if selected.after ≤ position then none else
    let id ← firstMatching (scope.matchesSlot text selected kind) 1
      (min (tree.leftLimit.eval scope) (tree.rightLimit.eval scope))
    return (id, selected.after)

private theorem reader_name (scope : Scope) (text : Text) (ctx : Predicate.ParseContext) (position : Nat) :
    reader.name scope text ctx position = Resolution.member scope text ctx position := by
  let ref := QualifiedNames.read text.bytes position
  cases packageMatch : sameName text (qualifier ref) ⟨scope.library.nameFirst, scope.library.nameAfter⟩ <;>
    cases objectMatch : sameName text (ScalarFunctions.Visibility.member ref) scope.library.protectedObject <;>
    cases wrapper : sameName text (qualifier ref) scope.library.protectedObject <;>
    simp [Reader.name, Resolution.member, reader, NameTest.fails, NameExpr.eval, show QualifiedNames.read text.bytes position = ref from rfl,
      packageMatch, objectMatch, wrapper]

theorem reader_meaning (scope : Scope) (text : Text) (ctx : Predicate.ParseContext)
    (position : Nat) (kind : RoutineKind) : reader.eval scope text ctx position kind = read scope text ctx position kind := by
  unfold Reader.eval read
  rw [reader_name]
  rfl

theorem reader_iff {scope text ctx position kind identity after} :
    reader.eval scope text ctx position kind = some (identity, after) ↔
      Selected scope text ctx position kind identity after := by
  rw [reader_meaning, read_iff]

def bodyHeader := expectedTokens "(Text : String; Context : Body_Context; Catalog : Function_Catalog; Position : Literal_Position; Kind : Packages.Routine_Kind) return Protected_Reference"

def precondition := expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog),"

def postcondition := expectedTokens "Post => (if Protected_Operation_At'Result.Id = 0 then Protected_Operation_At'Result = No_Protected_Reference else Catalog.Allows_Protected_Calls and then Catalog.Role in Main_Unit | Package_Routine and then Protected_Operation_At'Result.Id <= Catalog.Library_Info.Completed and then Protected_Operation_At'Result.Id <= Catalog.Library_Info.Protected_Routine_Count and then Catalog.Library_Info.Routines (Protected_Operation_At'Result.Id).Kind = Kind and then Protected_Operation_At'Result.After in Position + 1 .. Text'Last + 1)"

structure Checked (tokens : List String) : Prop where
  header : SourceBridge.functionHeader "protected_operation_at" "is" tokens = some (bodyHeader ++ precondition ++ postcondition)
  content : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "protected_operation_at" tokens = some reader.render

end Silver.Packages.ProtectedObjects.Resolution.Native
