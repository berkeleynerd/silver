module

public import Silver.ScalarCallSourceHeader
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.FunctionHeadNative
open PackageBindings Predicate SourceBridge

/-- Ordered disjuncts of Head_Hidden. The same mask and namespace selections
are used when a function or procedure resolves a bare name or a qualifier. -/
inductive HiddenTest
  | invalid | contextMask | extraMask | stringName | scalarName | booleanName
  | arrayName | arrayType | subtypeName | formal

def HiddenTest.eval (text : Text) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (name mask : NameSpan) : HiddenTest → Bool
  | .invalid => !validName text name
  | .contextMask => sameName text name ⟨ctx.maskFirst, ctx.maskAfter⟩
  | .extraMask => sameName text name mask
  | .stringName => decide (Compose.lookupName text.bytes ctx.names name.first name.after ≠ 0)
  | .scalarName => decide (ScalarExpression.lookup text.bytes ctx.scalarNames name.first name.after ≠ 0)
  | .booleanName => decide (BooleanBindings.lookup text.bytes ctx.booleanNames name.first name.after ≠ 0)
  | .arrayName => decide (ArrayBindings.lookup text.bytes ctx.arrayNames name.first name.after ≠ 0)
  | .arrayType => decide (ArrayBindings.lookupType text.bytes ctx.arrayTypes name.first name.after ≠ 0)
  | .subtypeName => decide (IntegerSubtypes.lookup text.bytes catalog.subtypes name.first name.after ≠ 0)
  | .formal => catalog.formals.any (sameName text name)

def HiddenTest.render : HiddenTest → List String
  | .invalid => expectedTokens "not Packages.Valid_Name (Text, Name)"
  | .contextMask => expectedTokens "Packages.Same_Name (Text, Name, (Context.Mask_First, Context.Mask_After))"
  | .extraMask => expectedTokens "Packages.Same_Name (Text, Name, Extra_Mask)"
  | .stringName => expectedTokens "Lookup_Name (Text, Context.Names, Name.First, Name.After) /= 0"
  | .scalarName => expectedTokens "Scalar_Expressions.Lookup (Text, Context.Scalar_Names, Name.First, Name.After) /= 0"
  | .booleanName => expectedTokens "Lookup_Boolean (Text, Context.Boolean_Names, Name.First, Name.After) /= 0"
  | .arrayName => expectedTokens "Array_Bindings.Lookup (Text, Context.Array_Names, Name.First, Name.After) /= 0"
  | .arrayType => expectedTokens "Array_Bindings.Lookup_Type (Text, Context.Array_Names.Types, Name.First, Name.After) /= 0"
  | .subtypeName => expectedTokens "Lookup_Subtype (Text, Catalog.Type_Names, Name.First, Name.After) /= 0"
  | .formal => expectedTokens "(for some Formal of Catalog.Formals => Packages.Same_Name (Text, Name, Formal))"

def hiddenTests : List HiddenTest :=
  [.invalid, .contextMask, .extraMask, .stringName, .scalarName, .booleanName, .arrayName, .arrayType, .subtypeName, .formal]

def hiddenTokens : List String := (hiddenTests.map HiddenTest.render).intersperse ["or", "else"] |>.flatten

theorem hidden_equation (text : Text) (ctx : ParseContext) (catalog : Visibility.Catalog) (name mask : NameSpan) :
    hiddenTests.any (HiddenTest.eval text ctx catalog name mask) = Visibility.hidden text ctx catalog name mask := by
  simp only [hiddenTests, List.any_cons, List.any_nil, Bool.or_false, HiddenTest.eval, Visibility.hidden,
    Bool.or_assoc]

abbrev Head := Option (Callee × Nat)

def lookup (text : Text) (catalog : Visibility.Catalog) (ref : QualifiedNames.Reference) : Visibility.Prefix → Head
  | .localFunctions =>
    let index := FunctionBindings.lookup text.bytes catalog.locals ref.first ref.after
    if index = 0 then none else some (.localFunction index, ref.after)
  | .packageFunctions =>
    let index := lookupRoutine text catalog.library (Visibility.member ref) true
    if index = 0 ∨ index ≤ catalog.library.protectedRoutineCount ∨ (catalog.library.routineAt index).kind ≠ .function then none
    else some (.packageFunction index, ref.after)

def lookupTokens : Visibility.Prefix → List String
  | .localFunctions => expectedTokens "Local := Functions.Lookup (Text, Catalog.Locals, Name.First, Name.After); return (if Local = 0 then No_Function_Head else (Local_Function, Reference.After, Local));"
  | .packageFunctions => expectedTokens "Library := Packages.Lookup_Routine (Text, Catalog.Library_Info, Name); if Library = 0 or else Library <= Catalog.Library_Info.Protected_Routine_Count or else Catalog.Library_Info.Routines (Library).Kind /= Packages.Function_Routine then return No_Function_Head; end if; return (Library_Function, Reference.After, Library);"

structure Resolver where
  bare : Visibility.Prefix
  library : Visibility.Prefix

def resolver : Resolver := ⟨.localFunctions, .packageFunctions⟩

def Resolver.eval (r : Resolver) (text : Text) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (position : Nat) (mask : NameSpan) : Head :=
  let ref := QualifiedNames.read text.bytes position
  let hidden := fun name => hiddenTests.any (HiddenTest.eval text ctx catalog name mask)
  if ref.after = 0 ∨ catalog.role = .noUserCalls ∨ catalog.role = .protectedAction then none
  else if ref.qualifierFirst = 0 then
    if hidden (Visibility.member ref) then none
    else if catalog.role = .main ∨ catalog.role = .closedLocal then lookup text catalog ref r.bare
    else lookup text catalog ref r.library
  else if catalog.role ≠ .main ∨
      sameName text (Visibility.qualifier ref) ⟨catalog.library.nameFirst, catalog.library.nameAfter⟩ = false ∨
      hidden (Visibility.qualifier ref) then none
  else lookup text catalog ref r.library

def Resolver.render (r : Resolver) : List String :=
  expectedTokens "Reference : constant Scalar_Expressions.Name_Reference := Scalar_Expressions.Read_Reference (Text, Position); Name : constant Packages.Name_Span := (Reference.First, Reference.After); Qualifier : constant Packages.Name_Span := (Reference.Qualifier_First, Reference.Qualifier_After); Local : Functions.Function_Count; Library : Packages.Routine_Count_Type; begin" ++
  expectedTokens "if Reference.After = 0 or else Catalog.Role in No_User_Calls | Protected_Action then return No_Function_Head; end if; if Reference.Qualifier_First = 0 then if Head_Hidden (Text, Context, Catalog, Name, Extra_Mask) then return No_Function_Head; end if; if Catalog.Role in Main_Unit | Closed_Local then" ++
  lookupTokens r.bare ++ expectedTokens "end if; elsif Catalog.Role /= Main_Unit or else not Packages.Same_Name (Text, Qualifier, (Catalog.Library_Info.Name_First, Catalog.Library_Info.Name_After)) or else Head_Hidden (Text, Context, Catalog, Qualifier, Extra_Mask) then return No_Function_Head; end if;" ++
  lookupTokens r.library ++ expectedTokens "end Resolve_Function;"

private theorem lookup_eq (text catalog ref whereFrom) :
    lookup text catalog ref whereFrom =
      (Visibility.pick text catalog ref whereFrom).map (fun callee => (callee, ref.after)) := by
  cases whereFrom <;> simp only [lookup, Visibility.pick, Visibility.nonzeroIndex]
  · split <;> rfl
  · by_cases zero : lookupRoutine text catalog.library (Visibility.member ref) true = 0
    · simp [zero]
    · simp only [zero, false_or, ↓reduceIte, Option.bind_some]
      split <;> simp_all [not_or] <;> grind

theorem resolution_equation (text : Text) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (position : Nat) : resolver.eval text ctx catalog position mask = Visibility.readHead text ctx catalog mask position := by
  unfold Resolver.eval Visibility.readHead
  dsimp only
  simp only [hidden_equation, lookup_eq, resolver]
  generalize QualifiedNames.read text.bytes position = ref
  cases role : catalog.role <;> by_cases after : ref.after = 0 <;> by_cases bare : ref.qualifierFirst = 0 <;>
    simp [Visibility.selectPrefix, role, after, bare]
  all_goals first
    | cases Visibility.hidden text ctx catalog (Visibility.member ref) mask <;> rfl
    | cases Visibility.hidden text ctx catalog (Visibility.qualifier ref) mask <;>
      cases sameName text (Visibility.qualifier ref) ⟨catalog.library.nameFirst, catalog.library.nameAfter⟩ <;> rfl

theorem resolve_iff {text ctx catalog mask position callee after} (bounded : position ≤ text.bytes.length + 1) :
    resolver.eval text ctx catalog position mask = some (callee, after) ↔
      Visibility.HeadAt text ctx catalog mask position callee after := by
  rw [resolution_equation, Visibility.readHead_iff bounded]

def resolverHeader := expectedTokens "(Text : String; Context : Body_Context; Catalog : Function_Catalog; Position : Literal_Position; Extra_Mask : Packages.Name_Span) return Function_Head"

structure Checked (tokens : List String) : Prop where
  hiddenHeader : functionHeader "head_hidden" "is" tokens = some (expectedTokens
    "(Text : String; Context : Body_Context; Catalog : Function_Catalog; Name, Extra_Mask : Packages.Name_Span) return Boolean")
  hiddenBody : expressionDeclaration "head_hidden" tokens = some (hiddenTokens, expectedTokens
    "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)")
  resolverSpec : functionHeader "resolve_function" ";" tokens = some (resolverHeader ++ expectedTokens
    "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog), Post => (if Resolve_Function'Result.Origin = No_Function then Resolve_Function'Result.After = 0 else Resolve_Function'Result.After in Position + 1 .. Text'Last + 1 and then Valid_Function_Head (Catalog, Resolve_Function'Result))")
  resolverImpl : functionHeader "resolve_function" "is" tokens = some resolverHeader
  resolverBody : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "resolve_function" tokens = some resolver.render

end Silver.ScalarFunctions.Occurrence.Mixed.FunctionHeadNative
