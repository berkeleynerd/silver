module

public import Silver.ScalarCallNativeInputMeaning
public import Silver.FunctionDeclarationAdmission

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.RoutineReturn
open Predicate Compose PackageBindings ScalarReadEffects SourceBridge

def formal (resultType : FunctionTypeResult) : FunctionBindings.Formal :=
  ⟨0, 0, resultType.kind, resultType.bounds, 0⟩

def domain (resultType : FunctionTypeResult) : ScalarType :=
  match resultType.kind with | .integer => .integer resultType.bounds | .boolean => .boolean

theorem formal_domain (resultType : FunctionTypeResult) (types : ArrayBindings.TypeEnvironment) :
    formalType (formal resultType) types = domain resultType := by
  cases resultType.kind <;> rfl

inductive Tree | invalid | result | guard (missing present : Tree)

def Tree.render : Tree → List String
  | .invalid => expectedTokens "return Invalid_Input;"
  | .result => expectedTokens "return Function_Result_At (Text, Context, Start, Scan.Facts, Result_Type, Catalog);"
  | .guard missing present => expectedTokens "if Start = 0 then" ++ missing.render ++
      expectedTokens "end if;" ++ present.render

def Tree.eval (calls : NativeInput.Calls) (resultType : FunctionTypeResult) (start : Nat) : Tree → NativeInput.Result
  | .invalid => NativeInput.invalid
  | .result => NativeInput.implementation.eval calls (formal resultType) start
  | .guard missing present => if start = 0 then missing.eval calls resultType start else present.eval calls resultType start

def implementation : Tree := .guard .invalid .result

def bodyTokens : List String :=
  expectedTokens "Start : constant Literal_Position := Take_Token (Text, Scan.Position, Return_Keyword); begin" ++
    implementation.render ++ expectedTokens "end Function_Return;"

def resultTokens : List String := expectedTokens
  "Read_Function_Input (Text, Context, Position, Facts, Catalog, (0, 0, Result_Type.Kind, Result_Type.Bounds, 0), Ordinary_Input, Array_Bindings.Empty_Values)"

def resultAspects : List String :=
  expectedTokens "with Global => null," ++
  expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog)," ++
  expectedTokens "Post => (Runtime => (if Function_Result_At'Result.After = 0 then Function_Result_At'Result = Invalid_Input else Function_Result_At'Result.After in Position + 1 .. Text'Last + 1)," ++
  expectedTokens "Static => Valid_Result_Reads (Catalog, No_Watched_Object, Function_Result_At'Result.After, Function_Result_At'Result.Reads))"

structure Checked (tokens : List String) : Prop where
  resultSignature : functionHeader "function_result_at" "is" tokens = some
    (expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Result_Type : Function_Type_Result; Catalog : Function_Catalog) return Input_Result")
  result : expressionDeclaration "function_result_at" tokens = some (resultTokens, resultAspects)
  terminal : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "function_return" tokens = some bodyTokens
  signature : functionHeader "function_return" "is" tokens = some
    (expectedTokens "(Text : String; Context : Body_Context; Scan : Body_Scan; Result_Type : Function_Type_Result; Catalog : Function_Catalog) return Input_Result")

/-- The written return selects the same catalogue and reached facts as its
ordinary body. Its synthesized formal always has zero nominal-array type. -/
noncomputable def read (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (scan : BodyScan) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) (resultType : FunctionTypeResult) :
    Option (ParsedInput ReadExpression) :=
  let start := fixedAfter file.prefixBytes scan.position "return" true
  if start = 0 then none else
    NativeInput.readAt file ctx catalog NativeInput.ordinary scan.facts (fun f => ctx.flow f) bodies lengths (formal resultType) start

noncomputable def native (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (scan : BodyScan) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) (resultType : FunctionTypeResult) : NativeInput.Result :=
  implementation.eval
    (NativeInput.callsAt file ctx catalog NativeInput.ordinary scan.facts (fun f => ctx.flow f) bodies lengths)
    resultType (fixedAfter file.prefixBytes scan.position "return" true)

theorem native_projection {file ctx catalog scan bodies lengths resultType} :
    native file ctx catalog scan bodies lengths resultType =
      NativeInput.projected ⟨ctx, catalog, none⟩ (read file ctx catalog scan bodies lengths resultType) := by
  by_cases zero : fixedAfter file.prefixBytes scan.position "return" true = 0
  · simp [native, implementation, Tree.eval, read, zero, NativeInput.projected]
  · simpa only [native, implementation, Tree.eval, read, zero, ↓reduceIte, NativeInput.ordinary] using
      (NativeInput.reached_projection (file := file) (ctx := ctx) (catalog := catalog)
        (policy := NativeInput.ordinary) (facts := scan.facts) (model := fun f => ctx.flow f)
        (bodies := bodies) (lengths := lengths) (formal := formal resultType)
        (fixedAfter_result_bound _ scan.position "return" true (by decide)))

theorem source_checks {file ctx catalog scan bodies lengths resultType input}
    (readers : (reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) bodies lengths).Valid
      ctx (fun f => ctx.flow f) bodies)
    (started : file.first ≤ scan.position) (bounded : scan.position ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount scan.facts)
    (within : scan.facts.path.Bounded) (arrays : ctx.ArraysReady file.prefixBytes) (bodyMode : ctx.elaborating = false)
    (accepted : read file ctx catalog scan bodies lengths resultType = some input) :
    let start := fixedAfter file.prefixBytes scan.position "return" true
    start ≠ 0 ∧ scan.position < start ∧
      PayloadFacts file (callerAt ctx) start input ∧
      input.value.term.check (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) input.value.nested bodies)
        (ctx.flow scan.facts) (domain resultType) = true ∧
      discharged (NativeInput.obligations input (callerAt ctx) bodies (ctx.flow scan.facts) (domain resultType)) = true := by
  dsimp only [read] at accepted
  split at accepted
  · contradiction
  · rename_i positive
    have advance := Expressions.model_fixed_advances _ _ "return" true bounded (by decide) positive
    have result := NativeInput.readAt_checked (file := file) (ctx := ctx) (catalog := catalog)
      (policy := NativeInput.ordinary) (facts := scan.facts) (bodies := bodies) (lengths := lengths)
      (formal := formal resultType) (input := input) readers (Nat.le_trans started (Nat.le_of_lt advance))
      (fixedAfter_result_bound _ _ "return" true (by decide)) compatible within arrays bodyMode accepted
    rw [formal_domain] at result
    exact ⟨positive, advance, result⟩

theorem native_accepted {file ctx catalog scan bodies lengths resultType}
    (accepted : (native file ctx catalog scan bodies lengths resultType).after ≠ 0) :
    ∃ input, read file ctx catalog scan bodies lengths resultType = some input ∧
      native file ctx catalog scan bodies lengths resultType = NativeInput.parsedResult ⟨ctx, catalog, none⟩ input := by
  rw [native_projection] at accepted
  cases parsed : read file ctx catalog scan bodies lengths resultType with
  | none => simp [parsed, NativeInput.projected, NativeInput.invalid] at accepted
  | some input => exact ⟨input, rfl, by rw [native_projection, parsed]; rfl⟩

end Silver.ScalarFunctions.Occurrence.Mixed.RoutineReturn
