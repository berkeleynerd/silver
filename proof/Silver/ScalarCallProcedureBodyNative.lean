module

public import Silver.ScalarExpressionFunctionSource
public import Silver.ProcedureDeclarationHeaderMeaning
public import Silver.ProcedureDeclarationHighEquations
public import Silver.ProcedureCompletedEffects
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureBodyNative
open Predicate Compose SourceBridge ApplicationPackages

/-- Procedure formals mask spellings throughout the closed routine body,
including all its local initializers and written output-prefix operands. -/
def closedCatalog (frame : ParserState) : Visibility.Catalog :=
  let first := frame.firstProcedureParameter
  let last := frame.procedures.parameters.length
  let count := if 0 < first ∧ first ≤ last then last - first + 1 else 0
  {role := .closedLocal
   locals := frame.functions
   library := {}
   subtypes := frame.subtypeNames
   formals := (List.range' first count).map fun i =>
      let formal := ProcedureBindings.parameter frame.procedures i
      ⟨formal.first, formal.after⟩
   allowsProtectedCalls := false}

/-- Exactly the source calls whose argument list or reader changed. The
stop and original procedure metadata also reach both statement readers. -/
structure Calls where
  locals : Source → ParserState → Bool → Visibility.Catalog → ParserState
  outputs : Source → ParserState → Nat → Visibility.Catalog → ParserState
  bodyTail : Source → ParseContext → BodyScan → BodyStop → Visibility.Catalog → ProcedureBindings.Metadata → ApplicationScan
  readBody : Source → ParseContext → BodyScan → BodyStop → Visibility.Catalog → ProcedureBindings.Metadata → ApplicationScan

abbrev Input := ProcedureDeclarationNative.BodyInput

structure Frame where
  input : Input
  catalog : Visibility.Catalog
  locals : ParserState
  bound : ParserState := invalidState
  start : ParserState := invalidState
  ready : ParserState := invalidState

def Frame.initial (calls : Calls) (input : Input) : Frame :=
  let c := closedCatalog input.frame
  ⟨input, c, calls.locals input.text input.frame input.arguments c, invalidState, invalidState, invalidState⟩

def bindInputs (text : Source) (header locals : ParserState) : ParserState :=
  if procedureFormalCount header = 0 then locals else procedureInputFrame text locals

def prepareOutputs (calls : Calls) (text : Source) (header start : ParserState)
    (declarationCount : Nat) (catalog : Visibility.Catalog) : ParserState :=
  if procedureFormalCount header = 0 then start else calls.outputs text start declarationCount catalog

def Frame.bindInputs (s : Frame) : Frame :=
  {s with bound := ProcedureBodyNative.bindInputs s.input.text s.input.frame s.locals}

def Frame.prepare (calls : Calls) (s : Frame) : Frame :=
  let start := {s.bound with position := fixedAfter s.input.text s.bound.position "begin" true}
  {s with start := start, ready := prepareOutputs calls s.input.text s.input.frame start s.locals.scalarNames.length s.catalog}

def procedureContext (ready : ParserState) (declarationCount : Nat) : ParseContext :=
  {contextFor ⟨ready, false, false⟩ true with declarationCount}

def Frame.context (s : Frame) : ParseContext := procedureContext s.ready s.locals.scalarNames.length

def Frame.initialized (s : Frame) : Bool := decide (s.ready.position > s.start.position)

def Frame.scan (s : Frame) : BodyScan := bodyFor ⟨s.ready, s.initialized, false⟩ true

structure Ending where
  result : ApplicationScan
  first : Nat
  after : Nat
  following : Nat

def Frame.ending (calls : Calls) (s : Frame) : Ending :=
  let result := if s.initialized then calls.bodyTail s.input.text s.context s.scan .endOnly s.catalog s.input.frame.procedures
    else calls.readBody s.input.text s.context s.scan .endOnly s.catalog s.input.frame.procedures
  let first := skipAt s.input.text (fixedAfter s.input.text result.scan.position "end" true)
  let after := nameAfter s.input.text first
  ⟨result, first, after, fixedAfter s.input.text after ";" false⟩

def Ending.Rejected (e : Ending) (i : Input) : Prop :=
  e.result.scan.position = 0 ∨ e.first = 0 ∨ e.after ≤ e.first ∨
    Named.equalName i.text i.first i.after e.first e.after = false ∨ e.following ≤ i.outer.position

instance (e : Ending) (i : Input) : Decidable (e.Rejected i) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem Ending.matched {e : Ending} {i : Input} (success : ¬e.Rejected i) :
    e.result.scan.position ≠ 0 ∧ e.first ≠ 0 ∧ e.first < e.after ∧
      Named.equalName i.text i.first i.after e.first e.after = true ∧ i.outer.position < e.following := by
  simp only [Rejected, not_or] at success
  exact ⟨success.1, success.2.1, Nat.lt_of_not_ge success.2.2.1,
    Bool.eq_true_of_ne_false success.2.2.2.1, Nat.lt_of_not_ge success.2.2.2.2⟩

def Ending.install (e : Ending) (i : Input) : ParserState :=
  {i.outer with
    position := e.following
    procedures := ProcedureBindings.append i.frame.procedures
      ⟨i.first, i.after, i.frame.firstProcedureParameter,
        procedureFormalCount i.frame, e.result.completedEffects⟩
    «hiding» := hideName i.text i.outer.hiding i.first i.after
    assignedInFunctions := i.outer.assignedInFunctions || e.result.scan.assigned
    subtypeNames := {i.outer.subtypeNames with hiddenCalls := i.outer.subtypeNames.hiddenCalls.add i.text i.first i.after}}

inductive Guard | locals | bound | ready

def Guard.render : Guard → List String
  | .locals => expectedTokens "Locals.Position = 0"
  | .bound => expectedTokens "Bound.Position = 0"
  | .ready => expectedTokens "Ready.Position = 0"

def Guard.position (s : Frame) : Guard → Nat
  | .locals => s.locals.position
  | .bound => s.bound.position
  | .ready => s.ready.position

inductive Tree
  | invalid
  | guard (test : Guard) (failure success : Tree)
  | bindInputs (next : Tree)
  | prepare (next : Tree)
  | body

def Tree.render : Tree → List String
  | .invalid => expectedTokens "return Invalid_State;"
  | .guard test failure success => expectedTokens "if" ++ test.render ++ expectedTokens "then" ++
      failure.render ++ expectedTokens "end if;" ++ success.render
  | .bindInputs next => (expectedTokens "declare Bound : constant Parser_State := (if Count = 0 then Locals else Procedure_Input_Frame" ++
    expectedTokens "(Text, Locals)); begin") ++
      next.render ++ expectedTokens "end;"
  | .prepare next => (expectedTokens "declare Start : constant Parser_State := (Bound with delta Position => Take_Token (Text," ++
    expectedTokens "Bound.Position, Begin_Keyword)); Ready : constant Parser_State := (if Count = 0 then Start else" ++
    expectedTokens "Procedure_Prefix (Text, Start, Locals.Scalar_Names.Count, Catalog)); begin") ++
      next.render ++ expectedTokens "end;"
  | .body =>
      (expectedTokens "declare Context : constant Body_Context := (Context_Of ((Ready, False, False), Procedure_Effects" ++
    expectedTokens "=> True) with delta Declaration_Count => Locals.Scalar_Names.Count); Initialized : constant" ++
    expectedTokens "Boolean := Ready.Position > Start.Position; Scan : constant Body_Scan := Body_Of ((Ready," ++
    expectedTokens "Initialized, False), Procedure_Effects => True);") ++
      (expectedTokens "Body_Result : constant Body_Scan := (if Initialized then Body_Tail (Text, Context, Scan," ++
    expectedTokens "End_Only, Catalog, Frame.Procedures) else Read_Body (Text, Context, Scan, End_Only, Catalog," ++
    expectedTokens "Frame.Procedures)); End_First : constant Literal_Position := Skip_At (Text, Take_Token (Text," ++
    expectedTokens "Body_Result.Position, End_Keyword)); End_After : constant Literal_Position := Name_After (Text," ++
    expectedTokens "End_First); Following : constant Literal_Position := Take_Token (Text, End_After, Semicolon);" ++
    expectedTokens "begin") ++
      (expectedTokens "if Body_Result.Position = 0 or else End_First = 0 or else End_After <= End_First or else not" ++
    expectedTokens "Equal_Name (Text, First, After, End_First, End_After) or else Following <= Outer.Position then" ++
    expectedTokens "return Invalid_State; end if;") ++
      (expectedTokens "Lemma_Procedure_Metadata_Append (Text, Frame.Procedures, (First, After," ++
    expectedTokens "Frame.First_Procedure_Parameter, Count, Completed_Effects (Body_Result)));") ++
      (expectedTokens "return (Outer with delta Position => Following, Procedures => Procedures.Append" ++
    expectedTokens "(Frame.Procedures, (First, After, Frame.First_Procedure_Parameter, Count, Completed_Effects" ++
    expectedTokens "(Body_Result))), Hiding => Hide_Name (Text, Outer.Hiding, First, After), Assigned_In_Functions" ++
    expectedTokens "=> Outer.Assigned_In_Functions or Body_Result.Assigned,") ++
      (expectedTokens "Subtype_Names => (Outer.Subtype_Names with delta Hidden_Calls => (for Operation in" ++
    expectedTokens "Names.Operation_Kind => Outer.Subtype_Names.Hidden_Calls (Operation) or else Name_Is (Text," ++
    expectedTokens "First, After, (case Operation is when Names.Output_Call => \"put_line\", when" ++
    expectedTokens "Names.Partial_Output_Call => \"put\", when Names.Argument_Call => \"first_or_default\", when" ++
    expectedTokens "Names.Validity_Call => \"input_is_valid\", when Names.Reject_Call => \"reject\"))))); end;")

def Tree.eval (calls : Calls) (s : Frame) : Tree → ParserState
  | .invalid => invalidState
  | .guard test failure success => if test.position s = 0 then failure.eval calls s else success.eval calls s
  | .bindInputs next => next.eval calls s.bindInputs
  | .prepare next => next.eval calls (s.prepare calls)
  | .body =>
      let e := s.ending calls
      if e.Rejected s.input then invalidState else e.install s.input

def implementation : Tree := .guard .locals .invalid
  (.bindInputs (.guard .bound .invalid (.prepare (.guard .ready .invalid .body))))

def bodyTokens : List String := (expectedTokens "Catalog : constant Function_Catalog := Local_Catalog (Frame, Procedure_Body => True); Locals :" ++
    expectedTokens "constant Parser_State := Function_Locals (Text, Frame, Arguments, Catalog); Count : constant" ++
    expectedTokens "Procedures.Formal_Count := (if Frame.First_Procedure_Parameter = 0 then 0 else" ++
    expectedTokens "Frame.Procedures.Parameter_Count - Frame.First_Procedure_Parameter + 1); begin") ++
    implementation.render ++ expectedTokens "end Procedure_Body_At;"

def signature : List String := (expectedTokens "(Text : String; Outer, Frame : Parser_State; First, After : Literal_Position; Arguments :" ++
    expectedTokens "Boolean) return Parser_State")

def aspects : List String :=
  (expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and" ++
    expectedTokens "then Valid_State (Text, Outer) and then Valid_State (Text, Frame) and then" ++
    expectedTokens "Outer.Procedures.Parameter_Count <= Frame.Procedures.Parameter_Count and then" ++
    expectedTokens "Frame.First_Procedure_Parameter <= Frame.Procedures.Parameter_Count and then" ++
    expectedTokens "Frame.Procedures.Count < Procedures.Max_Procedures and then Valid_Name_State (Text, First," ++
    expectedTokens "After) and then First > 0,") ++
  (expectedTokens "Post => Valid_State (Text, Procedure_Body_At'Result) and then (Procedure_Body_At'Result.Position" ++
    expectedTokens "= 0 or else Procedure_Body_At'Result.Position > Outer.Position)")

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "procedure_body_at" ";" tokens = some (signature ++ aspects)
  header : functionHeader "procedure_body_at" "is" tokens = some signature
  body : BooleanDeclarationNative.SourceChecks.ordinaryFunction "procedure_body_at" tokens = some bodyTokens

def declarationSignature : List String := expectedTokens
  "(Text : String; State : Parser_State; Arguments : Boolean) return Parser_State"

def declarationAspects : List String := (expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and" ++
    expectedTokens "then Valid_State (Text, State), Post => Valid_State (Text, Procedure_Declaration_At'Result) and" ++
    expectedTokens "then (Procedure_Declaration_At'Result.Position = 0 or else" ++
    expectedTokens "Procedure_Declaration_At'Result.Position > State.Position)")

structure DeclarationChecked (tokens : List String) : Prop where
  declaration : functionHeader "procedure_declaration_at" ";" tokens = some (declarationSignature ++ declarationAspects)
  header : functionHeader "procedure_declaration_at" "is" tokens = some declarationSignature
  body : BooleanDeclarationNative.SourceChecks.ordinaryFunction "procedure_declaration_at" tokens =
    some (ProcedureDeclarationNative.procedureDeclarationBody.render ++ expectedTokens "end Procedure_Declaration_At;")

def run (calls : Calls) (input : Input) : ParserState := implementation.eval calls (Frame.initial calls input)

/-- Complete raw branches of the original wrapper. Invalid inputs to the
locals, input binding, output prefix or any closing guard return Invalid_State. -/
theorem run_equation (calls : Calls) (input : Input) :
    let initial := Frame.initial calls input
    let bound := initial.bindInputs
    let ready := bound.prepare calls
    let ending := ready.ending calls
    run calls input =
      if initial.locals.position = 0 then invalidState else
      if bound.bound.position = 0 then invalidState else
      if ready.ready.position = 0 then invalidState else
      if ending.Rejected input then invalidState else ending.install input := rfl

theorem accepted {calls : Calls} {input : Input} (success : (run calls input).position ≠ 0) :
    let initial := Frame.initial calls input
    let bound := initial.bindInputs
    let ready := bound.prepare calls
    let ending := ready.ending calls
    initial.locals.position ≠ 0 ∧ bound.bound.position ≠ 0 ∧ ready.ready.position ≠ 0 ∧
      ¬ending.Rejected input ∧ run calls input = ending.install input := by
  dsimp only
  rw [run_equation] at success ⊢
  split at success
  · exact False.elim (success rfl)
  · rename_i locals
    rw [ite_eq_right locals]
    split at success
    · exact False.elim (success rfl)
    · rename_i bound
      rw [ite_eq_right bound]
      split at success
      · exact False.elim (success rfl)
      · rename_i ready
        rw [ite_eq_right ready]
        split at success
        · exact False.elim (success rfl)
        · rename_i ending
          exact ⟨locals, bound, ready, ending, ite_eq_right ending⟩

/-- Interpretation of the original outer declaration tree keeps its entire
ordinary parameter reader and calls this body at its actually derived header. -/
def declarationCalls (calls : Calls) : ProcedureDeclarationNative.Calls
  | .procedureBody => fun text outer frame first after arguments => run calls ⟨text, outer, frame, first, after, arguments⟩
  | fn => ProcedureDeclarationNative.modelCalls fn

def declaration (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool) : ParserState :=
  ProcedureDeclarationNative.procedureDeclarationBody.eval (declarationCalls calls)
    (ProcedureDeclarationNative.DeclarationInput.locals ⟨text, state, arguments⟩)

theorem declaration_equation (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool) :
    declaration calls text state arguments =
      ProcedureDeclarationNative.declarationEquation (declarationCalls calls) text state arguments :=
  ProcedureDeclarationNative.declaration_denotation _ _ _ _

def inputAt (text : Source) (state : ParserState) (arguments : Bool) : Input :=
  ⟨text, state, procedureHeaderFrame text state arguments, procedureNameFirst text state, procedureNameAfter text state, arguments⟩

/-- The accepted bare or explicit-formal header supplies the exact frame at
the written is-token before the procedure body executes. -/
theorem declaration_at (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool) :
    declaration calls text state arguments =
      if procedureHeaderRejected text state arguments then invalidState else
      if (procedureHeaderParameters text state arguments).position = 0 then invalidState else
      if (procedureHeaderFrame text state arguments).position = 0 then invalidState else
      run calls (inputAt text state arguments) := by
  rw [declaration_equation]
  dsimp +instances only [ProcedureDeclarationNative.declarationEquation, ProcedureDeclarationNative.declarationParts,
    ProcedureDeclarationNative.declarationInitial, ProcedureDeclarationNative.declarationRejected, declarationCalls,
    ProcedureDeclarationNative.modelCalls, tokenAfter, procedureHeaderRejected, procedureHeaderParameters, procedureHeaderFrame,
    procedureHeaderInitial, procedureHeaderOpen, procedureNameAfter, procedureNameFirst, inputAt]
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', or_assoc]

theorem declaration_stages {calls : Calls} {text : Source} {state : ParserState} {arguments : Bool}
    (success : (declaration calls text state arguments).position ≠ 0) :
    ¬procedureHeaderRejected text state arguments ∧ (procedureHeaderParameters text state arguments).position ≠ 0 ∧
      (procedureHeaderFrame text state arguments).position ≠ 0 ∧
      declaration calls text state arguments = run calls (inputAt text state arguments) := by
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
      · rename_i admitted
        exact ⟨allowed, parameters, admitted, ite_eq_right admitted⟩

theorem declaration_header {calls : Calls} {text : Source} {state : ParserState} {arguments : Bool}
    (valid : Expressions.ValidState text state) (success : (declaration calls text state arguments).position ≠ 0) :
    ProcedureHeaderReady text state arguments ∧ (run calls (inputAt text state arguments)).position ≠ 0 := by
  obtain ⟨allowed, parameters, _, equation⟩ := declaration_stages success
  exact ⟨procedureHeader_ready_from_checks valid allowed parameters, equation ▸ success⟩

/-- Both native signatures quantify over all declared SPARK inputs, including
the calls that return Invalid_State. Only the body parser linkage changes. -/
structure RawEquations (helpers : Calls) (native : ProcedureDeclarationNative.Calls) : Prop where
  body : ∀ input : Input, FunctionBindings.Native.ValidText input.text →
    ProcedureDeclarationNative.BodyDomain input.text input.outer input.frame input.first input.after →
      native .procedureBody input.text input.outer input.frame input.first input.after input.arguments = run helpers input
  outer : ∀ text, FunctionBindings.Native.ValidText text → ∀ state arguments,
    FunctionDeclarationNative.StateInput text state →
      native .procedureDeclaration text state arguments =
        ProcedureDeclarationNative.procedureDeclarationBody.eval native
          (ProcedureDeclarationNative.DeclarationInput.locals ⟨text, state, arguments⟩)

def linked (helpers : Calls) : ProcedureDeclarationNative.Calls
  | .procedureDeclaration => declaration helpers
  | fn => declarationCalls helpers fn

theorem linked_equations (helpers : Calls) : RawEquations helpers (linked helpers) where
  body := by intro input _ _; rfl
  outer := by
    intro text _ state arguments _
    change declaration helpers text state arguments = _
    rw [declaration_equation, ProcedureDeclarationNative.declaration_denotation]
    rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureBodyNative
