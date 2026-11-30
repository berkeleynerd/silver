module

public import Silver.ScalarCallNativeInputMeaning
public import Silver.ProcedurePrefixReadings

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
open Predicate Compose PackageBindings SourceBridge

def inputStart (text : Source) (frame : ParserState) : Nat :=
  fixedAfter text (nameAfter text (skipAt text frame.position)) ":=" false

inductive Guard | missingName | shortName | wrongName | missingValue | noProgress

def Guard.render : Guard → List String
  | .missingName => expectedTokens "First = 0"
  | .shortName => expectedTokens "After <= First"
  | .wrongName => expectedTokens "not Equal_Name (Text, First, After, Parameter.First, Parameter.After)"
  | .missingValue => expectedTokens "Value.After = 0"
  | .noProgress => expectedTokens "Following <= Frame.Position"

def Guard.eval (text : Source) (frame : ParserState) (formal : ProcedureBindings.Formal)
    (value : NativeInput.Result) : Guard → Bool
  | .missingName => decide (skipAt text frame.position = 0)
  | .shortName => decide (nameAfter text (skipAt text frame.position) ≤ skipAt text frame.position)
  | .wrongName => !Named.equalName text (skipAt text frame.position) (nameAfter text (skipAt text frame.position)) formal.first formal.after
  | .missingValue => decide (value.after = 0)
  | .noProgress => decide (fixedAfter text value.after ";" false ≤ frame.position)

def guards : List Guard := [.missingName, .shortName, .wrongName, .missingValue, .noProgress]

def finish (text : Source) (frame : ParserState) (formal : ProcedureBindings.Formal) (value : NativeInput.Result) : ParserState :=
  if guards.any (Guard.eval text frame formal value) then invalidState else
    appendProcedureParameter {frame with position := fixedAfter text value.after ";" false} formal

def bodyTokens : List String :=
  expectedTokens "First : constant Literal_Position := Skip_At (Text, Frame.Position); After : constant Literal_Position := Name_After (Text, First); Context : constant Body_Context := (Context_Of ((Read_Frame, False, False)) with delta Declaration_Count => Declaration_Count); Value : constant Input_Result := Read_Function_Input (Text, Context, Take_Token (Text, After, Assignment), Initial_Flow (Context), Catalog, Input_Formal (Parameter), Ordinary_Input, Array_Bindings.Empty_Values); Following : constant Literal_Position := Take_Token (Text, Value.After, Semicolon); begin if" ++
    List.intercalate (expectedTokens "or else") (guards.map Guard.render) ++
    expectedTokens "then return Invalid_State; end if; return Append_Procedure_Parameter ((Frame with delta Position => Following), Parameter); end Procedure_Prefix_Step;"

structure Checked (tokens : List String) : Prop where
  signature : functionHeader "procedure_prefix_step" "is" tokens = some
    (expectedTokens "(Text : String; Read_Frame, Frame : Parser_State; Parameter : Procedures.Formal; Declaration_Count : Scalar_Expressions.Binding_Count; Catalog : Function_Catalog) return Parser_State")
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "procedure_prefix_step" tokens = some bodyTokens

/-- Read_Frame stays fixed throughout the output prefix. Only Frame receives
the newly initialized output binding and the next original source cursor. -/
noncomputable def readInput (file : OriginalFile) (readFrame frame : ParserState) (formal : ProcedureBindings.Formal)
    (count : Nat) (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :=
  let ctx := procedurePrefixContext readFrame count
  NativeInput.readAt file ctx catalog NativeInput.ordinary (procedurePrefixFacts readFrame count)
    (fun facts => ctx.flow facts) bodies lengths (procedurePrefixFormal formal) (inputStart file.prefixBytes frame)

noncomputable def nativeStep (file : OriginalFile) (readFrame frame : ParserState) (formal : ProcedureBindings.Formal)
    (count : Nat) (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) : ParserState :=
  let ctx := procedurePrefixContext readFrame count
  let calls := NativeInput.callsAt file ctx catalog NativeInput.ordinary (procedurePrefixFacts readFrame count)
    (fun facts => ctx.flow facts) bodies lengths
  finish file.prefixBytes frame formal
    (NativeInput.implementation.eval calls (procedurePrefixFormal formal) (inputStart file.prefixBytes frame))

theorem nativeStep_projection {file readFrame frame formal count catalog bodies lengths} :
    nativeStep file readFrame frame formal count catalog bodies lengths =
      finish file.prefixBytes frame formal
        (NativeInput.projected ⟨procedurePrefixContext readFrame count, catalog, none⟩
          (readInput file readFrame frame formal count catalog bodies lengths)) := by
  dsimp only [nativeStep, readInput, inputStart]
  rw [NativeInput.reached_projection (fixedAfter_result_bound _ _ ":=" false (by decide))]
  rfl

structure StepAt (file : OriginalFile) (readFrame frame : ParserState) (formal : ProcedureBindings.Formal)
    (count : Nat) (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes)
    (input : ParsedInput ReadExpression) (final : ParserState) : Prop where
  namePositive : skipAt file.prefixBytes frame.position ≠ 0
  nameAdvances : skipAt file.prefixBytes frame.position < nameAfter file.prefixBytes (skipAt file.prefixBytes frame.position)
  nameMatches : Named.equalName file.prefixBytes (skipAt file.prefixBytes frame.position)
    (nameAfter file.prefixBytes (skipAt file.prefixBytes frame.position)) formal.first formal.after = true
  read : readInput file readFrame frame formal count catalog bodies lengths = some input
  valuePositive : input.after ≠ 0
  advances : frame.position < fixedAfter file.prefixBytes input.after ";" false
  installed : final = appendProcedureParameter {frame with position := fixedAfter file.prefixBytes input.after ";" false} formal
  accepted : final.position ≠ 0

theorem nativeStep_source {file readFrame frame formal count catalog bodies lengths}
    (accepted : (nativeStep file readFrame frame formal count catalog bodies lengths).position ≠ 0) :
    ∃ input, StepAt file readFrame frame formal count catalog bodies lengths input
      (nativeStep file readFrame frame formal count catalog bodies lengths) := by
  have projected := nativeStep_projection (file := file) (readFrame := readFrame) (frame := frame)
    (formal := formal) (count := count) (catalog := catalog) (bodies := bodies) (lengths := lengths)
  rw [projected] at accepted ⊢
  cases read : readInput file readFrame frame formal count catalog bodies lengths with
  | none =>
    simp [read, NativeInput.projected, NativeInput.invalid, finish, guards, Guard.eval, invalidState] at accepted
  | some input =>
    simp only [read, NativeInput.projected, Option.map_some, Option.getD_some, NativeInput.parsedResult] at accepted ⊢
    unfold finish at accepted
    split at accepted
    · contradiction
    · rename_i allowed
      have tests := allowed
      simp only [guards, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Guard.eval,
        decide_eq_true_eq, Bool.not_eq_true', not_or] at tests
      refine ⟨input, tests.1, by omega, Bool.of_not_eq_false tests.2.2.1, read, tests.2.2.2.1,
        by omega, ?_, ?_⟩
      · exact ite_eq_right allowed
      · simpa only [finish, ite_eq_right allowed] using accepted

/-- All output RHSs use the same pre-output context and facts. Calls and their
nested actuals contribute the same complete schema list as an ordinary input. -/
theorem StepAt.checked {file readFrame frame formal count catalog bodies lengths input final}
    (source : StepAt file readFrame frame formal count catalog bodies lengths input final)
    (readers : let ctx := procedurePrefixContext readFrame count
      (reachedSource file ctx catalog ⟨0, 0⟩ (fun facts => ctx.flow facts) bodies lengths).Valid ctx (fun facts => ctx.flow facts) bodies)
    (started : file.first ≤ inputStart file.prefixBytes frame)
    (compatible : ScalarMetadata.OverlayCompatible (procedurePrefixContext readFrame count).scalarNames
      (procedurePrefixContext readFrame count).declarationCount (procedurePrefixFacts readFrame count))
    (within : (procedurePrefixFacts readFrame count).path.Bounded)
    (arrays : (procedurePrefixContext readFrame count).ArraysReady file.prefixBytes) :
    let ctx := procedurePrefixContext readFrame count
    let flow := ctx.flow (procedurePrefixFacts readFrame count)
    let domain := formalType (procedurePrefixFormal formal) ctx.arrayTypes
    PayloadFacts file (callerAt ctx) (inputStart file.prefixBytes frame) input ∧
      input.value.term.check (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) input.value.nested bodies) flow domain = true ∧
      discharged (NativeInput.obligations input (callerAt ctx) bodies flow domain) = true := by
  exact NativeInput.readAt_checked (policy := NativeInput.ordinary) readers started
    (fixedAfter_result_bound _ _ ":=" false (by decide)) compatible within arrays rfl source.read

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
