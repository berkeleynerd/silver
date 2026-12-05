module

public import Silver.ScalarCallReadEffects
public import Silver.ScalarCallSourceFormals
public import Silver.ScalarExpressionFullResult
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReadEffects
open ScalarReadEffects PackageBindings ScalarFunctions ScalarFunctions.Occurrence SourceBridge

structure Context where
  catalog : Visibility.Catalog
  watch : WatchedObject
  definition : NameSpan
  kind : ScalarKind
  qualified : Bool
  head : Option Callee
  after : Nat
  reads : ReadEffect

structure Calls where
  objectRead : Metadata → WatchedObject → NameSpan → ScalarKind → Bool → ReadEffect
  calleeReads : Metadata → WatchedObject → StateSet → ReadEffect
  unionReads : ReadEffect → ReadEffect → ReadEffect
  signature : Visibility.Catalog → Option Callee → FunctionBindings.Signature

inductive Test
  | localRole | qualified | sameWatch | libraryFunction | failed
  | not (value : Test)
  | andThen (left right : Test)

def Test.render : Test → List String
  | .localRole => ["catalog", ".", "role", "in", "no_user_calls", "|", "closed_local"]
  | .qualified => ["qualified"]
  | .sameWatch => ["watch", "=", "(", "true", ",", "definition", ",", "kind", ")"]
  | .libraryFunction => ["head", ".", "origin", "=", "library_function"]
  | .failed => ["input", ".", "after", "=", "0"]
  | .not value => ["not"] ++ value.render
  | .andThen left right => left.render ++ ["and", "then"] ++ right.render

def Test.eval (ctx : Context) : Test → Bool
  | .localRole => decide (ctx.catalog.role = .noUserCalls ∨ ctx.catalog.role = .closedLocal)
  | .qualified => ctx.qualified
  | .sameWatch => decide (ctx.watch = some (ctx.definition, ctx.kind))
  | .libraryFunction => match ctx.head with | some (.packageFunction _) => true | _ => false
  | .failed => decide (ctx.after = 0)
  | .not value => !value.eval ctx
  | .andThen left right => left.eval ctx && right.eval ctx

inductive Effect
  | emptyStates (watched : Test)
  | input | object | callee
  | union (left right : Effect)
  | choose (test : Test) (yes no : Effect)
  | group (value : Effect)

def Effect.render : Effect → List String
  | .emptyStates watched => ["(", "packages", ".", "empty_state_set", ","] ++ watched.render ++ [",", "false", ")"]
  | .input => ["input", ".", "reads"]
  | .object => ["scalar_expressions", ".", "object_read", "(", "catalog", ".", "library_info", ",", "watch",
      ",", "definition", ",", "kind", ",", "qualified", ")"]
  | .callee => ["scalar_expressions", ".", "callee_reads", "(", "catalog", ".", "library_info", ",", "watch", ",",
      "catalog", ".", "library_info", ".", "routines", "(", "head", ".", "library_id", ")", ".", "may_read", ")"]
  | .union left right => ["scalar_expressions", ".", "union_reads", "("] ++ left.render ++ [","] ++ right.render ++ [")"]
  | .choose test yes no => ["if"] ++ test.render ++ ["then"] ++ yes.render ++ ["else"] ++ no.render
  | .group value => ["("] ++ value.render ++ [")"]

def Effect.eval (calls : Calls) (ctx : Context) : Effect → ReadEffect
  | .emptyStates watched => ⟨emptyStateSet, watched.eval ctx, false⟩
  | .input => ctx.reads
  | .object => calls.objectRead ctx.catalog.library ctx.watch ctx.definition ctx.kind ctx.qualified
  | .callee =>
      match ctx.head with
      | some (.packageFunction slot) => calls.calleeReads ctx.catalog.library ctx.watch (ctx.catalog.library.routineAt slot).mayRead
      | _ => noReads
  | .union left right => calls.unionReads (left.eval calls ctx) (right.eval calls ctx)
  | .choose test yes no => if test.eval ctx then yes.eval calls ctx else no.eval calls ctx
  | .group value => value.eval calls ctx

inductive Value
  | invalid
  | returned (reads : Effect)
  | choose (test : Test) (yes no : Value)

def Value.render : Value → List String
  | .invalid => ["scalar_expressions", ".", "invalid"]
  | .returned reads => ["(", "input", ".", "after", ",", "function_signature", "(", "catalog", ",", "head", ")",
      ".", "result_bounds", ",", "1", ",", "false", ","] ++ reads.render ++ [")"]
  | .choose test yes no => ["if"] ++ test.render ++ ["then"] ++ yes.render ++ ["else"] ++ no.render

def Value.eval (calls : Calls) (ctx : Context) : Value → FullResult
  | .invalid => fullInvalid
  | .returned reads => ⟨⟨ctx.after, (calls.signature ctx.catalog ctx.head).resultBounds, 1, false⟩, reads.eval calls ctx⟩
  | .choose test yes no => if test.eval ctx then yes.eval calls ctx else no.eval calls ctx

def bindingBody : Effect := .choose .localRole (.emptyStates (.andThen (.not .qualified) .sameWatch)) .object

def callBody : Value := .choose .failed .invalid <|
  .returned <| .group (.choose .libraryFunction (.union .input .callee) .input)

def modelCalls : Calls where
  objectRead := ScalarReadEffects.objectRead
  calleeReads := ScalarReadEffects.calleeReads
  unionReads := ScalarReadEffects.unionReads
  signature := fun catalog head => head.elim FunctionBindings.emptySignature (sourceSignature catalog)

theorem binding_denotation (calls : Calls) (ctx : Context) :
    bindingBody.eval calls ctx =
      if ctx.catalog.role = .noUserCalls ∨ ctx.catalog.role = .closedLocal then
        ⟨emptyStateSet, !ctx.qualified && decide (ctx.watch = some (ctx.definition, ctx.kind)), false⟩
      else calls.objectRead ctx.catalog.library ctx.watch ctx.definition ctx.kind ctx.qualified := by
  simp [bindingBody, Effect.eval, Test.eval]

/-- Keep the original input's complete effect in the local branch. Package
calls include exactly the original package routine's May_Read mask. -/
theorem call_denotation (calls : Calls) (ctx : Context) :
    callBody.eval calls ctx = if ctx.after = 0 then fullInvalid else
      ⟨⟨ctx.after, (calls.signature ctx.catalog ctx.head).resultBounds, 1, false⟩,
        match ctx.head with
        | some (.packageFunction slot) =>
          calls.unionReads ctx.reads (calls.calleeReads ctx.catalog.library ctx.watch (ctx.catalog.library.routineAt slot).mayRead)
        | _ => ctx.reads⟩ := by
  cases h : ctx.head with
  | none => simp [callBody, Value.eval, Effect.eval, Test.eval, h]
  | some callee => cases callee <;> simp [callBody, Value.eval, Effect.eval, Test.eval, h]

theorem binding_collector (ctx : Context) (names : Predicate.ParseContext) :
    bindingBody.eval modelCalls ctx =
      ReadEffects.bindingRead ⟨names, ctx.catalog, ctx.watch⟩ ctx.definition ctx.kind ctx.qualified := by
  rw [binding_denotation]
  cases h : ctx.catalog.role <;> simp [ReadEffects.bindingRead, h, modelCalls]

theorem call_collector (ctx : Context) (names : Predicate.ParseContext) (key : Key)
    (head : ctx.head = some key.callee) (physical : ctx.reads.Canonical) :
    callBody.eval modelCalls ctx = if ctx.after = 0 then fullInvalid else
      ⟨⟨ctx.after, (sourceSignature ctx.catalog key.callee).resultBounds, 1, false⟩,
        unionReads ctx.reads (ReadEffects.calleeRead ⟨names, ctx.catalog, ctx.watch⟩ key)⟩ := by
  rw [call_denotation, head]
  cases selected : key.callee <;> simp [modelCalls, ReadEffects.calleeRead, selected, unionReads_empty_right _ physical]

def bindingHeader := expectedTokens "(Catalog : Function_Catalog; Watch : Watched_Object; Definition : Packages.Name_Span; Kind : Functions.Scalar_Kind; Qualified : Boolean) return Scalar_Expressions.Read_Effect"
def callHeader := expectedTokens "(Catalog : Function_Catalog; Head : Function_Head; Watch : Watched_Object; Input : Input_Result) return Scalar_Expressions.Expression_Result"
def bindingAspects := expectedTokens "with Global => null, Post => (Static => Valid_Read_Effect (Catalog, Watch, Binding_Read'Result))"
def callAspects := expectedTokens "with Global => null, Pre => Valid_Function_Head (Catalog, Head), Post => (Static => (if Input.After = 0 then Call_Value'Result = Scalar_Expressions.Invalid else Call_Value'Result.After = Input.After and then Call_Value'Result.Operands = 1 and then not Call_Value'Result.Static and then Call_Value'Result.Bounds = Function_Signature (Catalog, Head).Result_Bounds and then (if Valid_Read_Effect (Catalog, Watch, Input.Reads) and then (Head.Origin /= Library_Function or else Packages.Within (Catalog.Library_Info.Routines (Head.Library_Id).May_Read, Catalog.Library_Info.State_Count)) then Valid_Read_Effect (Catalog, Watch, Call_Value'Result.Reads))))"

structure Checked (tokens : List String) : Prop where
  bindingSignature : functionHeader "binding_read" "is" tokens = some bindingHeader
  binding : expressionDeclaration "binding_read" tokens = some (bindingBody.render, bindingAspects)
  callSignature : functionHeader "call_value" "is" tokens = some callHeader
  call : expressionDeclaration "call_value" tokens = some (callBody.render, callAspects)

end Silver.ScalarExpression.Native.OutputReadEffects
