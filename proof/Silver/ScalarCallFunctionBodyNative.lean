module

public import Silver.ScalarCallRoutineReturn
public import Silver.ScalarExpressionFunctionSource
public import Silver.FunctionDeclarationOuterEquations
public import Silver.FunctionDeclarationOrdinaryEquations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.FunctionBodyNative
open Predicate Compose PackageBindings SourceBridge

/-- The four changed callees receive the same catalogue and full native
result records as the written wrapper. Parameter binding is unchanged. -/
structure Calls where
  locals : Source → ParserState → Bool → Visibility.Catalog → ParserState
  body : Source → ParseContext → BodyScan → BodyStop → Visibility.Catalog → ProcedureBindings.Metadata → BodyScan
  returned : Source → ParseContext → BodyScan → FunctionTypeResult → Visibility.Catalog → NativeInput.Result
  expression : Source → ParseContext → Nat → FunctionTypeResult → Visibility.Catalog → NativeInput.Result

structure Frame where
  text : Source
  outer : ParserState
  frame : ParserState
  first : Nat
  after : Nat
  resultType : FunctionTypeResult
  arguments : Bool
  catalog : Visibility.Catalog
  expressionForm : Bool
  locals : ParserState
  bound : ParserState := invalidState
  context : ParseContext := contextOf ⟨invalidState, false, false⟩
  following : Nat := 0
  assigned : Bool := false

def Frame.initial (calls : Calls) (text : Source) (outer frame : ParserState) (first after : Nat)
    (resultType : FunctionTypeResult) (arguments : Bool) : Frame :=
  let catalog := ExpressionFunctions.localCatalog frame
  let expressionForm := decide (fixedAfter text frame.position "(" false ≠ 0)
  {text, outer, frame, first, after, resultType, arguments, catalog, expressionForm,
    locals := if expressionForm then frame else calls.locals text frame arguments catalog}

def Frame.install (s : Frame) : ParserState :=
  {s.outer with
    position := s.following
    functions := FunctionBindings.append s.frame.functions
      ⟨s.first, s.after, s.frame.firstParameter,
        s.frame.functions.parameters.length - s.frame.firstParameter + 1,
        s.resultType.kind, s.resultType.bounds⟩
    «hiding» := hideName s.text s.outer.hiding s.first s.after
    assignedInFunctions := s.outer.assignedInFunctions || s.assigned
    subtypeNames := {s.outer.subtypeNames with hiddenCalls := s.outer.subtypeNames.hiddenCalls.add s.text s.first s.after}}

structure OrdinaryResult where
  scan : BodyScan
  value : NativeInput.Result
  endFirst : Nat
  endAfter : Nat

def ordinaryResult (calls : Calls) (s : Frame) : OrdinaryResult :=
  let start := {s.bound with position := fixedAfter s.text s.bound.position "begin" true}
  let scan := calls.body s.text s.context (bodyOf ⟨start, false, false⟩) .returnOnly s.catalog {}
  let value := calls.returned s.text s.context scan s.resultType s.catalog
  let endFirst := skipAt s.text (fixedAfter s.text (fixedAfter s.text value.after ";" false) "end" true)
  ⟨scan, value, endFirst, nameAfter s.text endFirst⟩

def OrdinaryResult.rejected (result : OrdinaryResult) (s : Frame) : Bool :=
  decide (result.scan.position = 0) || decide (result.value.after = 0) || decide (result.endFirst = 0) ||
    decide (result.endAfter ≤ result.endFirst) || !Named.equalName s.text s.first s.after result.endFirst result.endAfter

inductive Guard | locals | bound | following

def Guard.render : Guard → List String
  | .locals => expectedTokens "Locals.Position = 0"
  | .bound => expectedTokens "Bound.Position = 0"
  | .following => expectedTokens "Following <= Outer.Position"

def Guard.eval (s : Frame) : Guard → Bool
  | .locals => decide (s.locals.position = 0)
  | .bound => decide (s.bound.position = 0)
  | .following => decide (s.following ≤ s.outer.position)

inductive Tree
  | invalid
  | installed
  | guard (test : Guard) (failure success : Tree)
  | bound (next : Tree)
  | context (next : Tree)
  | forms (next : Tree)

def Tree.render : Tree → List String
  | .invalid => expectedTokens "return Invalid_State;"
  | .installed => (expectedTokens "return (Outer with delta Position => Following, Functions => Functions.Append (Frame.Functions, (First, After, Frame.First_Parameter," ++
    expectedTokens "Frame.Functions.Parameter_Count - Frame.First_Parameter + 1, Result_Type.Kind, Result_Type.Bounds)), Hiding => Hide_Name (Text," ++
    expectedTokens "Outer.Hiding, First, After), Assigned_In_Functions => Outer.Assigned_In_Functions or Assigned, Subtype_Names => (Outer.Subtype_Names with" ++
    expectedTokens "delta Hidden_Calls => (for Operation in Names.Operation_Kind => Outer.Subtype_Names.Hidden_Calls (Operation) or else Name_Is (Text, First," ++
    expectedTokens "After, (case Operation is when Names.Output_Call => \"put_line\" , when Names.Partial_Output_Call => \"put\" , when Names.Argument_Call =>" ++
    expectedTokens "\"first_or_default\" , when Names.Validity_Call => \"input_is_valid\" , when Names.Reject_Call => \"reject\" )))));")
  | .guard test failure success => expectedTokens "if" ++ test.render ++ expectedTokens "then" ++
      failure.render ++ expectedTokens "end if;" ++ success.render
  | .bound next => expectedTokens "declare Bound : constant Parser_State := Parameter_Frame (Text, Locals); begin" ++
      next.render ++ expectedTokens "end;"
  | .context next => (expectedTokens "declare Context : constant Body_Context := (Context_Of ((Bound, False, False)) with delta Declaration_Count => Locals.Scalar_Names.Count);" ++
    expectedTokens "begin") ++
      next.render ++ expectedTokens "end;"
  | .forms next => (expectedTokens "if Expression_Form then Following := Expression_Body (Text, Context, Bound.Position, Result_Type, Catalog).After; else declare Start :" ++
    expectedTokens "constant Parser_State := (Bound with delta Position => Take_Token (Text, Bound.Position, Begin_Keyword)); Body_Result : constant Body_Scan" ++
    expectedTokens ":= Body_Tail (Text, Context, Body_Of ((Start, False, False)), Return_Only, Catalog, Procedures.Empty_Metadata); Value : constant" ++
    expectedTokens "Input_Result := Function_Return (Text, Context, Body_Result, Result_Type, Catalog); End_First : constant Literal_Position := Skip_At (Text," ++
    expectedTokens "Take_Token (Text, Take_Token (Text, Value.After, Semicolon), End_Keyword)); End_After : constant Literal_Position := Name_After (Text," ++
    expectedTokens "End_First); begin if Body_Result.Position = 0 or else Value.After = 0 or else End_First = 0 or else End_After <= End_First or else not" ++
    expectedTokens "Equal_Name (Text, First, After, End_First, End_After) then return Invalid_State; end if; Following := Take_Token (Text, End_After," ++
    expectedTokens "Semicolon); Assigned := Body_Result.Assigned; end; end if;") ++ next.render

def Tree.eval (calls : Calls) (s : Frame) : Tree → ParserState
  | .invalid => invalidState
  | .installed => s.install
  | .guard test failure success => if test.eval s then failure.eval calls s else success.eval calls s
  | .bound next => next.eval calls {s with bound := parameterFrame s.text s.locals}
  | .context next => next.eval calls {s with context :=
      {contextOf ⟨s.bound, false, false⟩ with declarationCount := s.locals.scalarNames.length}}
  | .forms next =>
      if s.expressionForm then
        next.eval calls {s with following := (calls.expression s.text s.context s.bound.position s.resultType s.catalog).after}
      else
        let result := ordinaryResult calls s
        if result.rejected s then invalidState else
          next.eval calls {s with following := fixedAfter s.text result.endAfter ";" false, assigned := result.scan.assigned}

def implementation : Tree :=
  .guard .locals .invalid (.bound (.guard .bound .invalid (.context (.forms (.guard .following .invalid .installed)))))

def bodyTokens : List String := (expectedTokens "Catalog : constant Function_Catalog := Local_Catalog (Frame, Procedure_Body => False); Expression_Form : constant Boolean := Take_Token" ++
    expectedTokens "(Text, Frame.Position, Left_Parenthesis) /= 0; Locals : constant Parser_State := (if Expression_Form then Frame else Function_Locals (Text," ++
    expectedTokens "Frame, Arguments, Catalog)); Following : Literal_Position; Assigned : Boolean := False; begin Lemma_Function_Metadata_Append (Text," ++
    expectedTokens "Frame.Functions, (First, After, Frame.First_Parameter, Frame.Functions.Parameter_Count - Frame.First_Parameter + 1, Result_Type.Kind," ++
    expectedTokens "Result_Type.Bounds));") ++
  implementation.render ++ expectedTokens "end Function_Body_At;"

def signature : List String := (expectedTokens "(Text : String; Outer : Parser_State; Frame : Parser_State; First, After : Literal_Position; Result_Type : Function_Type_Result; Arguments :" ++
    expectedTokens "Boolean) return Parser_State")

def aspects : List String := (expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_State (Text, Outer) and then" ++
    expectedTokens "Valid_State (Text, Frame) and then Outer.Functions.Parameter_Count <= Frame.Functions.Parameter_Count and then Frame.First_Parameter > 0 and" ++
    expectedTokens "then Frame.First_Parameter <= Frame.Functions.Parameter_Count and then Frame.Functions.Count < Functions.Max_Functions and then" ++
    expectedTokens "Valid_Name_State (Text, First, After) and then First > 0 and then not Scalars.Is_Empty (Result_Type.Bounds), Post => Valid_State (Text," ++
    expectedTokens "Function_Body_At'Result) and then (Function_Body_At'Result.Position = 0 or else Function_Body_At'Result.Position > Outer.Position)")

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "function_body_at" ";" tokens = some (signature ++ aspects)
  header : functionHeader "function_body_at" "is" tokens = some signature
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "function_body_at" tokens = some bodyTokens

def declarationSignature : List String := expectedTokens
  "(Text : String; State : Parser_State; Arguments : Boolean) return Parser_State"

def declarationAspects : List String := (expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_State (Text, State), Post =>" ++
    expectedTokens "Valid_State (Text, Function_Declaration_At'Result) and then (Function_Declaration_At'Result.Position = 0 or else" ++
    expectedTokens "Function_Declaration_At'Result.Position > State.Position)")

structure DeclarationChecked (tokens : List String) : Prop where
  declaration : functionHeader "function_declaration_at" ";" tokens = some (declarationSignature ++ declarationAspects)
  header : functionHeader "function_declaration_at" "is" tokens = some declarationSignature
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "function_declaration_at" tokens =
    some (FunctionDeclarationNative.functionDeclarationBody.render ++ expectedTokens "end Function_Declaration_At;")

def run (calls : Calls) (text : Source) (outer frame : ParserState) (first after : Nat)
    (resultType : FunctionTypeResult) (arguments : Bool) : ParserState :=
  implementation.eval calls (Frame.initial calls text outer frame first after resultType arguments)

/-- A successful ordinary branch stores its own terminal cursor and assignment
flag; the return's complete native record is not reduced to an old actual. -/
theorem ordinary_installed {calls text outer frame first after resultType arguments}
    (ordinary : fixedAfter text frame.position "(" false = 0)
    (accepted : (run calls text outer frame first after resultType arguments).position ≠ 0) :
    let initial := Frame.initial calls text outer frame first after resultType arguments
    let bound := parameterFrame text initial.locals
    let entered := {initial with bound := bound, context :=
      {contextOf ⟨bound, false, false⟩ with declarationCount := initial.locals.scalarNames.length}}
    let result := ordinaryResult calls entered
    initial.locals.position ≠ 0 ∧ bound.position ≠ 0 ∧ result.rejected entered = false ∧
      outer.position < fixedAfter text result.endAfter ";" false ∧
      run calls text outer frame first after resultType arguments =
        ({entered with following := fixedAfter text result.endAfter ";" false, assigned := result.scan.assigned} : Frame).install := by
  dsimp only
  simp only [run, implementation, Tree.eval, Frame.initial, ordinary, ne_eq, not_true_eq_false,
    decide_false, Bool.false_eq_true, ↓reduceIte, Guard.eval, decide_eq_true_eq] at accepted ⊢
  split at accepted
  · contradiction
  · rename_i locals
    rw [ite_eq_right locals]
    split at accepted
    · contradiction
    · rename_i bound
      rw [ite_eq_right bound]
      split at accepted
      · contradiction
      · rename_i result
        rw [ite_eq_right result]
        split at accepted
        · contradiction
        · rename_i progress
          rw [ite_eq_right progress]
          exact ⟨locals, bound, Bool.eq_false_iff.mpr result, Nat.lt_of_not_ge progress, rfl⟩

/-- The original declaration reader keeps its unchanged parameter and result
readers and invokes the mixed wrapper at the very header they constructed. -/
def declarationCalls (calls : Calls) : FunctionDeclarationNative.Calls
  | .functionBody => run calls
  | fn => FunctionDeclarationNative.modelCalls fn

def declaration (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool) : ParserState :=
  FunctionDeclarationNative.functionDeclarationBody.eval (declarationCalls calls)
    ({text, state, arguments} : FunctionDeclarationNative.Frame).locals

theorem declaration_equation (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool) :
    declaration calls text state arguments =
      FunctionDeclarationNative.declarationEquation (declarationCalls calls) text state arguments :=
  FunctionDeclarationNative.declaration_denotation _ _ _ _

theorem declaration_at (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool) :
    declaration calls text state arguments =
      if functionHeaderRejected text state arguments then invalidState else
      if (functionHeaderParameters text state arguments).position = 0 then invalidState else
      if (functionHeaderResult text state arguments).after = 0 ∨
          (functionHeaderFrame text state arguments).position = 0 then invalidState else
      run calls text state (functionHeaderFrame text state arguments)
        (functionNameFirst text state) (functionNameAfter text state)
        (functionHeaderResult text state arguments) arguments := by
  rw [declaration_equation]
  dsimp +instances only [FunctionDeclarationNative.declarationEquation,
    FunctionDeclarationNative.declarationParts, FunctionDeclarationNative.declarationInitial,
    FunctionDeclarationNative.declarationRejected, declarationCalls, FunctionDeclarationNative.modelCalls,
    tokenAfter, functionHeaderRejected, functionHeaderParameters, functionHeaderResult, functionHeaderFrame,
    functionHeaderInitial, functionNameAfter, functionNameFirst]
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', or_assoc]

/-- No legacy call-free function reading is assumed in these header stages. -/
theorem declaration_stages {calls : Calls} {text : Source} {state : ParserState} {arguments : Bool}
    (success : (declaration calls text state arguments).position ≠ 0) :
    ¬functionHeaderRejected text state arguments ∧
    (functionHeaderParameters text state arguments).position ≠ 0 ∧
    (functionHeaderResult text state arguments).after ≠ 0 ∧
    (functionHeaderFrame text state arguments).position ≠ 0 ∧
    declaration calls text state arguments =
      run calls text state (functionHeaderFrame text state arguments)
        (functionNameFirst text state) (functionNameAfter text state)
        (functionHeaderResult text state arguments) arguments := by
  rw [declaration_at] at success ⊢
  split at success
  · exact False.elim (success rfl)
  · rename_i allowed
    rw [ite_eq_right allowed]
    split at success
    · exact False.elim (success rfl)
    · rename_i parameters
      rw [ite_eq_right parameters]
      split at success
      · exact False.elim (success rfl)
      · rename_i body
        exact ⟨allowed, parameters, fun zero => body (Or.inl zero),
          fun zero => body (Or.inr zero), ite_eq_right body⟩

theorem declaration_header {calls : Calls} {text : Source} {state : ParserState} {arguments : Bool}
    (valid : Expressions.ValidState text state) (success : (declaration calls text state arguments).position ≠ 0) :
    FunctionHeaderReady text state arguments ∧
      (run calls text state (functionHeaderFrame text state arguments)
        (functionNameFirst text state) (functionNameAfter text state)
        (functionHeaderResult text state arguments) arguments).position ≠ 0 := by
  obtain ⟨allowed, parameters, result, _, equation⟩ := declaration_stages success
  exact ⟨functionHeader_ready_of_parts valid allowed parameters result, equation ▸ success⟩

/-- The interpreted native wrapper has its complete declared domain. The
source-derived fresh-frame facts belong to callers, not to this equation. -/
structure RawEquations (helpers : Calls) (native : FunctionDeclarationNative.Calls) : Prop where
  body : ∀ text, FunctionBindings.Native.ValidText text → ∀ outer frame first after resultType arguments,
    FunctionDeclarationNative.BodyInput text outer frame first after resultType →
      native .functionBody text outer frame first after resultType arguments =
        run helpers text outer frame first after resultType arguments
  outer : ∀ text, FunctionBindings.Native.ValidText text → ∀ state arguments,
    FunctionDeclarationNative.StateInput text state →
      native .functionDeclaration text state arguments =
        FunctionDeclarationNative.functionDeclarationBody.eval native
          ({text, state, arguments} : FunctionDeclarationNative.Frame).locals

def linked (helpers : Calls) : FunctionDeclarationNative.Calls
  | .functionDeclaration => declaration helpers
  | fn => declarationCalls helpers fn

theorem linked_equations (helpers : Calls) : RawEquations helpers (linked helpers) where
  body := by intro text _ outer frame first after resultType arguments _; rfl
  outer := by
    intro text _ state arguments _
    change declaration helpers text state arguments = _
    rw [declaration_equation, FunctionDeclarationNative.declaration_denotation]
    rfl

end Silver.ScalarFunctions.Occurrence.Mixed.FunctionBodyNative
