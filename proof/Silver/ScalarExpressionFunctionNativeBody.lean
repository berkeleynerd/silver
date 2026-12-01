module

public import Silver.ScalarExpressionFunctionNativeResult
public import Silver.ScalarExpressionFunctionPackageSourceReaders
public import Silver.PredicateBasicEquations

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.NativeBody
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed SourceBridge Packages ApplicationPackageDeclarations

inductive Tree | reject | readAndClose | guard (missing present : Tree)

def Tree.render : Tree → List String
  | .reject => expectedTokens "return Invalid_Input;"
  | .readAndClose =>
      expectedTokens "declare Value : constant Input_Result := Function_Result_At (Text, Context, Start, Initial_Flow (Context), Result_Type, Catalog);" ++
      expectedTokens "Following : constant Literal_Position := Take_Token (Text, Take_Token (Text, Value.After, Right_Parenthesis), Semicolon);" ++
      expectedTokens "begin return (if Following = 0 then Invalid_Input else (Following, Value.Reads)); end;"
  | .guard missing present => expectedTokens "if Start = 0 then" ++ missing.render ++ expectedTokens "end if;" ++ present.render

def close (text : Source) (value : NativeInput.Result) : NativeInput.Result :=
  let following := fixedAfter text (fixedAfter text value.after ")" false) ";" false
  if following = 0 then NativeInput.invalid else ⟨following, value.reads⟩

def Tree.eval (text : Source) (calls : NativeInput.Calls) (mark : FunctionTypeResult) (start : Nat) : Tree → NativeInput.Result
  | .reject => NativeInput.invalid
  | .readAndClose => close text (NativeInput.implementation.eval calls (RoutineReturn.formal mark) start)
  | .guard missing present => if start = 0 then missing.eval text calls mark start else present.eval text calls mark start

def implementation : Tree := .guard .reject .readAndClose

def signature : List String := expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Result_Type : Function_Type_Result; Catalog : Function_Catalog) return Input_Result"

def aspects : List String :=
  expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)," ++
  expectedTokens "Post => (Runtime => (if Expression_Body'Result.After = 0 then Expression_Body'Result = Invalid_Input else Expression_Body'Result.After in Position + 1 .. Text'Last + 1)," ++
  expectedTokens "Static => Valid_Result_Reads (Catalog, No_Watched_Object, Expression_Body'Result.After, Expression_Body'Result.Reads))"

def bodyTokens : List String :=
  expectedTokens "Start : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis); begin" ++
  implementation.render ++ expectedTokens "end Expression_Body;"

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "expression_body" ";" tokens = some (signature ++ aspects)
  header : functionHeader "expression_body" "is" tokens = some signature
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "expression_body" tokens = some bodyTokens

def projected (effects : ReadEffects.Context) (body : Option CheckedBody) : NativeInput.Result :=
  (body.map fun b => ⟨b.after, (NativeInput.parsedResult effects b.result.originalInput).reads⟩).getD NativeInput.invalid

private theorem original_after (r : Result) : r.originalInput.after = r.after := by cases r <;> rfl

private theorem close_result (text : Source) (effects : ReadEffects.Context) (answer : Option Result) :
    close text (NativeInput.projected effects (answer.map Result.originalInput)) =
      projected effects (do
        let result ← answer
        let after := fixedAfter text (fixedAfter text result.after ")" false) ";" false
        if after = 0 then none else some ⟨result, after⟩) := by
  cases answer with
  | none => simp only [close, NativeInput.projected, NativeInput.invalid, Option.map_none, Option.getD_none,
      BasicNative.fixedAfter_zero, ↓reduceIte, projected, Option.bind_eq_bind, Option.bind_none]
  | some r =>
    simp only [close, NativeInput.projected, Option.map_some, Option.getD_some, NativeInput.parsedResult,
      original_after, Option.bind_eq_bind, Option.bind_some]
    split <;> rfl

/-- The ordinary input policy selects the same complete native record for this
expression body. The returned cursor includes both closing tokens; its read
mask comes solely from the one result evaluated at the declaration's entry. -/
theorem expression_body {file : OriginalFile} {ctx : ParseContext} {catalog : Visibility.Catalog}
    {facts : ActiveFlow} {model : ActiveFlow → Flow} {bodies : Bodies} {lengths : ConditionGrammar file.prefixBytes}
    (mark : FunctionTypeResult) {position : Nat} (started : file.first ≤ position)
    (valid : (reachedSource file ctx catalog NativeInput.ordinary.mask model bodies lengths).Valid ctx model bodies)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts) (within : facts.path.Bounded) :
    let readers := reachedSource file ctx catalog NativeInput.ordinary.mask model bodies lengths
    let grammar := PackageShape.reachedDeclaration readers .allElements facts
    let calls := NativeInput.callsAt file ctx catalog NativeInput.ordinary facts model bodies lengths
    let start := fixedAfter file.prefixBytes position "(" false
    implementation.eval file.prefixBytes calls mark start = projected ⟨ctx, catalog, none⟩
      (readBody grammar (callerAt ctx) bodies position (model facts) (RoutineReturn.domain mark)) := by
  let text := file.prefixBytes
  let readers := reachedSource file ctx catalog NativeInput.ordinary.mask model bodies lengths
  let grammar := PackageShape.reachedDeclaration readers .allElements facts
  let calls := NativeInput.callsAt file ctx catalog NativeInput.ordinary facts model bodies lengths
  let start := fixedAfter text position "(" false
  let read := readResult grammar (callerAt ctx) bodies start (model facts) (RoutineReturn.domain mark)
  change (if start = 0 then NativeInput.invalid else close text (NativeInput.implementation.eval calls (RoutineReturn.formal mark) start)) = _
  by_cases missing : start = 0
  · simp only [missing, ↓reduceIte]
    change NativeInput.invalid = projected _ (if start = 0 then none else _)
    rw [ite_eq_left missing]
    rfl
  · rw [ite_eq_right missing]
    have bounds := ApplicationPackageObjectRows.fixed_window (by decide) missing
    have eq : read.map Result.originalInput = NativeInput.readAt file ctx catalog NativeInput.ordinary facts model bodies lengths
        (RoutineReturn.formal mark) start :=
      result_input (integers := readers.integer .allElements facts) mark (Nat.le_trans started (Nat.le_of_lt bounds.1)) bounds.2
        (valid.condition .allElements) compatible within
    have raw := NativeInput.reached_projection (file := file) (ctx := ctx) (catalog := catalog) (policy := NativeInput.ordinary)
      (facts := facts) (model := model) (bodies := bodies) (lengths := lengths) (formal := RoutineReturn.formal mark) bounds.2
    change NativeInput.implementation.eval calls (RoutineReturn.formal mark) start = NativeInput.projected _ _ at raw
    rw [← eq] at raw
    rw [raw, close_result]
    change _ = projected _ (if start = 0 then none else _)
    rw [ite_eq_right missing]
    rfl

noncomputable def runPackageBody (h : PackageHeader) (file : OriginalFile) (prior : Prefix)
    (valid : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes h.frame) : NativeInput.Result :=
  let ctx := h.context
  let facts := ActiveFlow.initial ctx.scalarNames (initialFacts ctx.hasArguments)
  let bodies := prior.bodies (initialState h.signature.info.stateSchema)
  let lengths := reachedInherited file.prefixBytes ctx [] valid framed.native.base.2.1
  let calls := NativeInput.callsAt file ctx h.catalog NativeInput.ordinary facts ctx.flow bodies lengths
  implementation.eval file.prefixBytes calls ⟨0, h.item.resultKind, h.item.resultBounds, 0⟩
    (fixedAfter file.prefixBytes h.frame.position "(" false)

theorem package_body_record (h : PackageHeader) {file : OriginalFile} (prior : Prefix)
    (original : file.Valid) (valid : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes h.frame)
    (started : file.first ≤ h.frame.position) :
    runPackageBody h file prior valid framed = projected ⟨h.context, h.catalog, none⟩
      (readBody (h.sourceReaders file prior valid framed) (callerAt h.context)
        (prior.bodies (initialState h.signature.info.stateSchema)) h.frame.position (initialFlow h.context) h.item.resultDomain) :=
  expression_body (catalog := h.catalog) (model := h.context.flow) ⟨0, h.item.resultKind, h.item.resultBounds, 0⟩ started
    (h.sourceReaders_valid prior original valid framed) (ScalarMetadata.initial_compatible _ _ _) (initial_path_bounded h.context)

/-- Any particular body returned at this original header has exactly this
native result, so the semantic and metadata consumers can share one witness. -/
theorem readPackage_record {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {prior : Prefix} {body : CheckedBody} (original : file.Valid) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed) (started : file.first ≤ globals.position)
    (parsed : let h := packageHeader file.prefixBytes globals info
      let readers := h.sourceReaders file prior valid (packageHeader_frame valid framed typed)
      readPackage file (fun _ _ => readers) globals info prior = some body) :
    let h := packageHeader file.prefixBytes globals info
    runPackageBody h file prior valid (packageHeader_frame valid framed typed) = ⟨body.after, h.bodyReads body⟩ := by
  let h := packageHeader file.prefixBytes globals info
  let entered := packageHeader_frame valid framed typed
  let readers := h.sourceReaders file prior valid entered
  have grammar := h.sourceReaders_original prior original valid entered
  have eligible := (readPackage_source (grammars := fun _ _ => readers) started grammar parsed).1
  obtain ⟨order, _, cursor, _⟩ := packageHeader_source eligible
  have fromHeader : file.first ≤ h.frame.position := cursor ▸ Nat.le_trans started (Nat.le_of_lt order.progress)
  dsimp only [readPackage] at parsed
  rw [ite_eq_left eligible] at parsed
  obtain ⟨same, accepted, returned⟩ := Option.bind_eq_some_iff.mp parsed
  split at returned
  · cases returned
    have result := package_body_record h prior original valid entered fromHeader
    rw [accepted] at result
    exact result
  · contradiction

/-- The original matched header supplies the exact native expression-body
record whose exit cursor and state-read mask are written back to metadata. -/
theorem matched_package_record {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {prior : Prefix} {out : ApplicationPackageBodies.CompletionResult} (original : file.Valid) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed) (started : file.first ≤ globals.position)
    (completed : readMatchedPackageCompletion file globals info prior valid framed typed = some out) :
    let h := packageHeader file.prefixBytes globals info
    let entered := packageHeader_frame valid framed typed
    let readers := h.sourceReaders file prior valid entered
    ∃ body start closePos, BodyAt readers (callerAt h.context) h.frame.position body start closePos ∧
      runPackageBody h file prior valid entered = ⟨body.after, h.bodyReads body⟩ ∧
      out = h.finish globals body.after (h.bodyReads body).stateReads := by
  obtain ⟨body, start, closePos, parsed, spelling, finished, _⟩ :=
    readMatchedPackageCompletion_source original valid framed typed started completed
  exact ⟨body, start, closePos, spelling, readPackage_record original valid framed typed started parsed, finished⟩

end Silver.ScalarFunctions.ExpressionFunctions.NativeBody
