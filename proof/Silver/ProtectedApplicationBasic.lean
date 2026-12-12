module

public import Silver.ScalarOutputAssignmentBodies
public import Silver.ScalarProcedureCallNativeHead

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages SourceBridge ScalarReadEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarExpression.Native

/-- These are the actual arguments of one Application_Basic invocation. The
read-effect fields represented outside `BodyScan` still belong to Ada's
Body_Scan; the permission and acquisition fields belong to Application_Scan. -/
structure Frame where
  text : Text
  ctx : ParseContext
  input : ApplicationScan
  catalog : Visibility.Catalog
  procedures : ProcedureBindings.Metadata

/-- Only called subprograms are parameters. Their enclosing arguments are
fixed by the invocation; the getter receives the parsed RHS and chosen kind,
and the procedure receives the exact resolved identity and head cursor. -/
structure Calls where
  getter : Nat → ScalarKind → FullResult
  procedure : ProcedureCallNative.Identity → Nat → ApplicationScan
  basic : ApplicationScan
  validBody : BodyScan → Bool

/-- Assignment to Result.Scan copies all Body_Scan fields and preserves both
outer fields, even for a rejecting callee and arbitrary callback results. -/
def copyBody (input body : ApplicationScan) : ApplicationScan :=
  {body with
    allowProcedureCalls := input.allowProcedureCalls
    acquiresProtected := input.acquiresProtected}

def Frame.enabled (f : Frame) : Bool :=
  f.catalog.allowsProtectedCalls && decide (f.catalog.library.protectedObject ≠ {})

def Frame.rhs (f : Frame) : Nat :=
  tokenAfter f.text.bytes (nameAfter f.text.bytes (skipAt f.text.bytes f.input.scan.position)) (.symbol ":=")

def Frame.scalar (f : Frame) : Nat := scalarTarget f.text.bytes f.ctx f.input.scan.position
def Frame.flag (f : Frame) : Nat := booleanTarget f.text.bytes f.ctx f.input.scan.position

def Frame.kind (f : Frame) : ScalarKind := if f.scalar ≠ 0 then .integer else .boolean

def Frame.definition (f : Frame) : NameSpan :=
  if f.scalar ≠ 0 then
    let row := ScalarExpression.binding f.ctx.scalarNames f.scalar
    ⟨row.first, row.after⟩
  else
    let row := BooleanBindings.binding f.ctx.booleanNames f.flag
    ⟨row.first, row.after⟩

inductive GetterTest | immutableScalar | empty | outside | immutableFlag

def GetterTest.eval (f : Frame) (value : FullResult) : GetterTest → Bool
  | .immutableScalar => !(ScalarExpression.binding f.ctx.scalarNames f.scalar).mutable
  | .empty => value.bounds.isEmpty
  | .outside => !(value.bounds.included (ScalarExpression.binding f.ctx.scalarNames f.scalar).declaredBounds)
  | .immutableFlag => !(BooleanBindings.binding f.ctx.booleanNames f.flag).mutable

def GetterTest.render : GetterTest → List String
  | .immutableScalar => expectedTokens "not Context.Scalar_Names.Items (Scalar).Mutable"
  | .empty => expectedTokens "Scalars.Is_Empty (Value.Bounds)"
  | .outside => expectedTokens "not Included (Value.Bounds, Context.Scalar_Names.Items (Scalar).Declared_Bounds)"
  | .immutableFlag => expectedTokens "not Context.Boolean_Names.Items (Flag).Mutable"

inductive GetterField | position | reads | writes | assigned | acquired

def GetterField.update (f : Frame) (value : FullResult) (result : ApplicationScan) : GetterField → ApplicationScan
  | .position => {result with scan := {result.scan with position := tokenAfter f.text.bytes value.after (.symbol ";")}}
  | .reads => result.withReadEffect (unionReads f.input.readEffect value.reads)
  | .writes =>
    let written := ReadEffects.bindingRead ⟨f.ctx, f.catalog, none⟩ f.definition f.kind false
    {result with writes := stateUnion f.input.writes written.stateReads}
  | .assigned => {result with scan := {result.scan with assigned := true}}
  | .acquired => {result with acquiresProtected := true}

def GetterField.render : GetterField → List String
  | .position => expectedTokens "Result.Scan.Position := Take_Token (Text, Value.After, Semicolon);"
  | .reads => expectedTokens "Result.Scan.Reads := Scalar_Expressions.Union_Reads (Input.Scan.Reads, Value.Reads);"
  | .writes => expectedTokens "Result.Scan.Writes := Packages.Union (Input.Scan.Writes," ++
      expectedTokens "Binding_Read (Catalog, No_Watched_Object, Definition, Kind, False).State_Reads);"
  | .assigned => expectedTokens "Result.Scan.Assigned := True;"
  | .acquired => expectedTokens "Result.Acquires_Protected := True;"

structure Getter where
  scalarTests : List GetterTest
  flagTests : List GetterTest
  fields : List GetterField

def getter : Getter :=
  ⟨[.immutableScalar, .empty, .outside], [.immutableFlag], [.position, .reads, .writes, .assigned, .acquired]⟩

def Getter.rejected (g : Getter) (f : Frame) (value : FullResult) : Bool :=
  (if f.scalar ≠ 0 then g.scalarTests else g.flagTests).any (GetterTest.eval f value)

def Getter.updated (g : Getter) (f : Frame) (value : FullResult) : ApplicationScan :=
  let result := if f.scalar ≠ 0 then
    {f.input with scan := {f.input.scan with facts := f.input.scan.facts.replace f.scalar value.bounds}}
    else f.input
  g.fields.foldl (GetterField.update f value) result

def Getter.eval (g : Getter) (calls : Calls) (f : Frame) (value : FullResult) : ApplicationScan :=
  if g.rejected f value then invalidApplication f.input else
    let result := g.updated f value
    if result.scan.position ≤ f.input.scan.position ∨ calls.validBody result.scan ≠ true then
      invalidApplication f.input
    else result

def invalidTokens := expectedTokens "then return Invalid_Application (Input); end if;"

def Getter.render (g : Getter) : List String :=
  expectedTokens "if Scalar /= 0 then if" ++
  List.intercalate ["or", "else"] (g.scalarTests.map GetterTest.render) ++ invalidTokens ++
  expectedTokens "Definition := (Context.Scalar_Names.Items (Scalar).First, Context.Scalar_Names.Items (Scalar).After);" ++
  expectedTokens "Result.Scan.Facts.Values (Scalar) := Value.Bounds; else if" ++
  List.intercalate ["or", "else"] (g.flagTests.map GetterTest.render) ++ invalidTokens ++
  expectedTokens "Definition := (Context.Boolean_Names.Items (Flag).First, Context.Boolean_Names.Items (Flag).After); end if;" ++
  g.fields.flatMap GetterField.render ++
  expectedTokens "if Result.Scan.Position <= Input.Scan.Position or else not Valid_Body (Text, Context, Result.Scan)" ++
  invalidTokens ++ expectedTokens "return Result;"

def acquiring (catalog : Visibility.Catalog) : ProcedureCallNative.Identity → Bool
  | .localProcedure _ => false
  | .libraryProcedure id => decide (id ≤ catalog.library.protectedRoutineCount) ||
      (catalog.library.routineAt id).acquiresProtected

inductive ProcedureField | call | semicolon | acquired

def ProcedureField.update (calls : Calls) (f : Frame) (id : ProcedureCallNative.Identity) (after : Nat)
    (result : ApplicationScan) : ProcedureField → ApplicationScan
  | .call => copyBody result (calls.procedure id after)
  | .semicolon => {result with scan := bodyToken f.text.bytes result.scan (.symbol ";")}
  | .acquired => {result with acquiresProtected := true}

def ProcedureField.render : ProcedureField → List String
  | .call => expectedTokens "Result.Scan := Procedure_Call (Text, Context, Input.Scan, Catalog, Procedure_Catalog, Head);"
  | .semicolon => expectedTokens "Result.Scan := Body_Token (Text, Context, Result.Scan, Semicolon);"
  | .acquired => expectedTokens "Result.Acquires_Protected := True;"

structure Procedure where
  fields : List ProcedureField

def procedure : Procedure := ⟨[.call, .semicolon, .acquired]⟩

def Procedure.updated (p : Procedure) (calls : Calls) (f : Frame) (id : ProcedureCallNative.Identity)
    (after : Nat) : ApplicationScan :=
  p.fields.foldl (ProcedureField.update calls f id after) f.input

def Procedure.eval (p : Procedure) (calls : Calls) (f : Frame) (id : ProcedureCallNative.Identity)
    (after : Nat) : ApplicationScan :=
  let result := p.updated calls f id after
  if result.scan.position ≤ f.input.scan.position then invalidApplication f.input else result

def Procedure.render (p : Procedure) : List String :=
  p.fields.flatMap ProcedureField.render ++
  expectedTokens "if Result.Scan.Position <= Input.Scan.Position" ++ invalidTokens ++ expectedTokens "return Result;"

inductive Fallback | basic

def Fallback.eval (calls : Calls) (f : Frame) : Fallback → ApplicationScan
  | .basic => copyBody f.input calls.basic

def Fallback.render : Fallback → List String
  | .basic => expectedTokens "Result.Scan := Basic_Body (Text, Context, Input.Scan, Catalog," ++
      expectedTokens "Procedure_Catalog, Input.Allow_Procedure_Calls); return Result;"

structure Body where
  getter : Getter
  procedure : Procedure
  fallback : Fallback

def implementation : Body := ⟨getter, procedure, .basic⟩

/-- `none` means execution reaches the ordinary fallback. A selected getter
or procedure returns `some`, including every rejecting path; rejection never
retries the ordinary grammar. The procedure arm is an ELSIF of RHS /= 0. -/
def Body.attempt (body : Body) (calls : Calls) (f : Frame) : Option ApplicationScan :=
  if f.enabled then
    if f.rhs ≠ 0 then
      if f.scalar ≠ 0 ∨ f.flag ≠ 0 then
        let value := calls.getter f.rhs f.kind
        if value.after ≠ 0 then some (body.getter.eval calls f value) else none
      else none
    else if f.input.allowProcedureCalls then
      (ProcedureCallNative.resolver.eval f.text f.ctx f.catalog f.procedures f.input.scan.position).bind fun (id, after) =>
        if acquiring f.catalog id then some (body.procedure.eval calls f id after) else none
    else none
  else none

def Body.eval (body : Body) (calls : Calls) (f : Frame) : ApplicationScan :=
  (body.attempt calls f).getD (body.fallback.eval calls f)

def declarations : List String :=
  expectedTokens "Result : Application_Scan (Input.Count) := Input; First, After, RHS : Literal_Position;" ++
  expectedTokens "Scalar : Scalar_Expressions.Binding_Count; Flag : Boolean_Count; Definition : Packages.Name_Span;" ++
  expectedTokens "Kind : Functions.Scalar_Kind; Value : Scalar_Expressions.Expression_Result; Head : Procedure_Head; begin"

def Body.render (body : Body) : List String :=
  declarations ++
  expectedTokens "if Catalog.Allows_Protected_Calls and then Catalog.Library_Info.Protected_Object /= Packages.No_Name then" ++
  expectedTokens "First := Skip_At (Text, Input.Scan.Position); After := Name_After (Text, First); RHS := Take_Token (Text, After, Assignment);" ++
  expectedTokens "if RHS /= 0 then Scalar := Scalar_Target (Text, Context, Input.Scan.Position);" ++
  expectedTokens "Flag := Boolean_Target (Text, Context, Input.Scan.Position); if Scalar /= 0 or else Flag /= 0 then" ++
  expectedTokens "Kind := (if Scalar /= 0 then Functions.Integer_Kind else Functions.Boolean_Kind);" ++
  expectedTokens "Value := Read_User_Call (Text, Context, RHS, Input.Scan.Facts, Catalog, Kind, Ordinary_Input," ++
  expectedTokens "Array_Bindings.Empty_Values, Protected_Getter => True); if Value.After /= 0 then" ++
  body.getter.render ++ expectedTokens "end if; end if; elsif Input.Allow_Procedure_Calls then" ++
  expectedTokens "Head := Resolve_Procedure (Text, Context, Catalog, Procedure_Catalog, Input.Scan.Position);" ++
  expectedTokens "if Head.Origin = Library_Procedure and then (Head.Library_Id <= Catalog.Library_Info.Protected_Routine_Count" ++
  expectedTokens "or else Catalog.Library_Info.Routines (Head.Library_Id).Acquires_Protected) then" ++
  body.procedure.render ++ expectedTokens "end if; end if; end if;" ++
  body.fallback.render ++ expectedTokens "end Application_Basic;"

def signature : List String :=
  expectedTokens "(Text : String; Context : Body_Context; Input : Application_Scan; Catalog : Function_Catalog;" ++
  expectedTokens "Procedure_Catalog : Procedures.Metadata) return Application_Scan"

def contract : List String :=
  expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
  expectedTokens "and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Input.Scan)" ++
  expectedTokens "and then Valid_Function_Catalog (Text, Catalog) and then Procedures.Valid_Metadata (Text, Procedure_Catalog)," ++
  expectedTokens "Post => Application_Basic'Result.Count = Input.Count" ++
  expectedTokens "and then Application_Basic'Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls" ++
  expectedTokens "and then Valid_Body (Text, Context, Application_Basic'Result.Scan)" ++
  expectedTokens "and then (Application_Basic'Result.Scan.Position = 0 or else" ++
  expectedTokens "Application_Basic'Result.Scan.Position > Input.Scan.Position)"

structure Checked (tokens : List String) : Prop where
  header : functionHeader "application_basic" "is" tokens = some (signature ++ contract)
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "application_basic" tokens =
    some implementation.render

end Silver.Packages.ProtectedObjects.ApplicationBasic
