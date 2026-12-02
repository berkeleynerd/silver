module

public import Silver.ScalarArrayAssignmentOperands
public import Silver.ScalarCallLoopHeader
public import Silver.ScalarExpressionNativeExpressions

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Counted
open Compose Predicate PackageBindings ScalarReadEffects ScalarExpression.Native SourceBridge

def mode : ScalarExpression.ArrayReadMode := .mutableElements

def callTokens (arrayMode : ScalarExpression.ArrayReadMode) : List String :=
  expectedTokens "Read_Scalar_In_Flow (Text, Context, Position, Facts, Mask_First, Mask_After, Array_Reads => Scalar_Expressions." ++
    [ScalarExpression.Native.ArrayReadMode.token arrayMode] ++ expectedTokens ", Catalog => Catalog, Watch => Watch)"

def header : List String := expectedTokens
  "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Mask_First : Literal_Position; Mask_After : Literal_Position; Catalog : Function_Catalog := No_Functions; Watch : Watched_Object := No_Watched_Object) return Scalar_Expressions.Expression_Result"

def aspects : List String :=
  expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
  expectedTokens "and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Flow (Context, Facts)" ++
  expectedTokens "and then Position <= Text'Last + 1 and then Valid_Name_State (Text, Mask_First, Mask_After)," ++
  expectedTokens "Post => (Runtime => Read_Counted_Bound'Result.After = 0 or else (Read_Counted_Bound'Result.After in Position + 1 .. Text'Last + 1 and then Read_Counted_Bound'Result.Operands > 0)," ++
  expectedTokens "Static => Read_Counted_Bound'Result =" ++ callTokens mode ++
  expectedTokens "and then Valid_Result_Reads (Catalog, Watch, Read_Counted_Bound'Result.After, Read_Counted_Bound'Result.Reads))," ++
  expectedTokens "Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 22)"

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "read_counted_bound" ";" tokens = some (header ++ aspects)
  implementation : functionHeader "read_counted_bound" "is" tokens = some header
  body : expressionDeclaration "read_counted_bound" tokens = some (callTokens mode, [])

/-- Both loop scanners pass the new binder's source span before widening the
entry flow. Read_Counted_Bound forwards the catalogue and watch unchanged. -/
noncomputable def read (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (binder : NameSpan) (watch : WatchedObject) (facts : ActiveFlow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (p : Nat) : FullResult :=
  (NativeInput.callsAt file ctx catalog ⟨binder, mode, watch⟩ facts
    (fun f => ctx.flow f) bodies lengths).integer p

structure At (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (binder : NameSpan) (watch : WatchedObject) (facts : ActiveFlow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (p : Nat) (value : CheckedInteger) (result : FullResult) : Prop where
  parsed : ((reachedSource file ctx catalog binder ctx.flow bodies lengths).integer mode facts).At p value.original
  source : Facts file (callerAt ctx) ExpressionActual.integer p value.original
  inferred : Loops.infer ctx bodies (ctx.flow facts) value = some value.bounds
  advance : p < value.original.after
  bounded : value.original.after ≤ file.prefixBytes.length + 1
  operands : value.original.value.term.readCount ≤ ScalarExpression.maxOperands
  resultEq : result = ArrayWriteNative.resultOf ⟨ctx, catalog, watch⟩ value

attribute [local irreducible] reachedSource ReadEffects.complete

theorem read_original {file : OriginalFile} {ctx catalog binder watch facts bodies lengths p}
    (readers : (reachedSource file ctx catalog binder (fun f => ctx.flow f) bodies lengths).Valid
      ctx (fun f => ctx.flow f) bodies)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (present : (read file ctx catalog binder watch facts bodies lengths p).after ≠ 0) :
    ∃ value, At file ctx catalog binder watch facts bodies lengths p value (read file ctx catalog binder watch facts bodies lengths p) := by
  let g := (reachedSource file ctx catalog binder (fun f => ctx.flow f) bodies lengths).integer mode facts
  let e : ReadEffects.Context := ⟨ctx, catalog, watch⟩
  change (integerResult e bodies (ctx.flow facts) (g.read p)).after ≠ 0 at present
  obtain ⟨value, checked, raw, count, result⟩ := ArrayWriteNative.original_integer g e bodies (ctx.flow facts) p present
  have parsed := (g.recognizes bounded).mp raw
  have span := g.bounds bounded parsed
  refine ⟨value, parsed, readers.integer mode facts compatible within started bounded parsed, ?_, span.1, span.2, count, result⟩
  obtain ⟨original, _, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨bounds, inferred, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact inferred

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Counted
