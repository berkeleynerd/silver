module

public import Silver.ScalarCallOutputPrefixSequence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
open Compose Predicate PackageBindings SourceBridge

/-- The native loop reads its entire formal window from the fixed Frame;
only Result receives the bindings installed by an output assignment. -/
noncomputable def loop (file : OriginalFile) (readFrame : ParserState) (count : Nat)
    (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    Nat → Nat → ParserState → ParserState
  | 0, _, current => if current.position = 0 then invalidState else current
  | remaining + 1, index, current =>
    if current.position = 0 then invalidState else
      let formal := ProcedureBindings.parameter readFrame.procedures index
      if formal.mode = .output then
        let next := nativeStep file readFrame current formal count catalog bodies lengths
        if next.position = 0 then invalidState else
          loop file readFrame count catalog bodies lengths remaining (index + 1) next
      else loop file readFrame count catalog bodies lengths remaining (index + 1) current

private theorem run_zero {file readFrame count catalog bodies lengths formals frame}
    (zero : frame.position = 0) : run file readFrame count catalog bodies lengths formals frame = invalidState := by
  rw [run.eq_def]
  dsimp only
  rw [ite_eq_left zero]

/-- The increasing native index and the source-order list traverse exactly
the same fixed declaration window, including immediate failure on a bad step. -/
theorem loop_eq_run (file : OriginalFile) (readFrame : ParserState) (count : Nat)
    (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes)
    (remaining index : Nat) (current : ParserState) :
    loop file readFrame count catalog bodies lengths remaining index current =
      run file readFrame count catalog bodies lengths
        ((List.range' index remaining).map (ProcedureBindings.parameter readFrame.procedures)) current := by
  induction remaining generalizing index current with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, loop, run]
    by_cases zero : current.position = 0
    · simp only [zero, ↓reduceIte]
    · simp only [zero, ↓reduceIte]
      by_cases output : (ProcedureBindings.parameter readFrame.procedures index).mode = .output
      · rw [ite_eq_left output, ite_eq_right (not_not_intro output)]
        split
        · rename_i failed
          exact (run_zero failed).symm
        · exact ih _ _
      · rw [ite_eq_right output, ite_eq_left output]
        exact ih _ _

inductive PrefixTree | invalid | iterate | guard (failure success : PrefixTree)

def PrefixTree.render : PrefixTree → List String
  | .invalid => expectedTokens "return Invalid_State;"
  | .guard failure success => expectedTokens "if Frame.Position = 0 then" ++ failure.render ++
      expectedTokens "end if;" ++ success.render
  | .iterate => (expectedTokens "while Index <= Frame.Procedures.Parameter_Count loop pragma Loop_Invariant (Index in Frame.First_Procedure_Parameter .." ++
    expectedTokens "Frame.Procedures.Parameter_Count + 1); pragma Loop_Invariant (Valid_State (Text, Result)); pragma Loop_Invariant (Result.Position >=" ++
    expectedTokens "Frame.Position); pragma Loop_Invariant (Result.Functions = Frame.Functions); pragma Loop_Invariant (Result.Procedures = Frame.Procedures);" ++
    expectedTokens "pragma Loop_Invariant (Result.Scalar_Names.Count >= Frame.Scalar_Names.Count); pragma Loop_Invariant (Static => Procedure_Prefix_Model" ++
    expectedTokens "(Text, Frame, Frame, Frame.First_Procedure_Parameter, Declaration_Count, Catalog) = Procedure_Prefix_Model (Text, Frame, Result, Index," ++
    expectedTokens "Declaration_Count, Catalog)); pragma Loop_Variant (Increases => Index); if Frame.Procedures.Parameters (Index).Mode = Procedures.Output then" ++
    expectedTokens "Result := Procedure_Prefix_Step (Text, Frame, Result, Frame.Procedures.Parameters (Index), Declaration_Count, Catalog); if Result.Position =" ++
    expectedTokens "0 then return Invalid_State; end if; end if; Index := Index + 1; end loop; return Result;")

noncomputable def PrefixTree.eval (file : OriginalFile) (frame : ParserState) (count : Nat)
    (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) : PrefixTree → ParserState
  | .invalid => invalidState
  | .guard failure success => if frame.position = 0 then failure.eval file frame count catalog bodies lengths
      else success.eval file frame count catalog bodies lengths
  | .iterate => loop file frame count catalog bodies lengths
      (frame.procedures.parameters.length + 1 - frame.firstProcedureParameter) frame.firstProcedureParameter frame

def prefixImplementation : PrefixTree := .guard .invalid .iterate

def prefixBodyTokens : List String :=
  expectedTokens "Result : Parser_State := Frame; Index : Procedure_Parameter_Cursor := Frame.First_Procedure_Parameter; begin" ++
  prefixImplementation.render ++ expectedTokens "end Procedure_Prefix;"

def prefixSignature : List String := expectedTokens
  "(Text : String; Frame : Parser_State; Declaration_Count : Scalar_Expressions.Binding_Count; Catalog : Function_Catalog) return Parser_State"

def prefixAspects : List String := (expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog)" ++
    expectedTokens "and then Valid_State (Text, Frame) and then Frame.First_Procedure_Parameter > 0 and then Declaration_Count <= Frame.Scalar_Names.Count, Post" ++
    expectedTokens "=> (Runtime => Valid_State (Text, Procedure_Prefix'Result) and then (Procedure_Prefix'Result.Position = 0 or else" ++
    expectedTokens "(Procedure_Prefix'Result.Position >= Frame.Position and then Procedure_Prefix'Result.Functions = Frame.Functions and then" ++
    expectedTokens "Procedure_Prefix'Result.Procedures = Frame.Procedures and then Procedure_Prefix'Result.Scalar_Names.Count >= Frame.Scalar_Names.Count))," ++
    expectedTokens "Static => Procedure_Prefix'Result = Procedure_Prefix_Model (Text, Frame, Frame, Frame.First_Procedure_Parameter, Declaration_Count," ++
    expectedTokens "Catalog))")

structure PrefixChecked (tokens : List String) : Prop where
  declaration : functionHeader "procedure_prefix" ";" tokens = some (prefixSignature ++ prefixAspects)
  header : functionHeader "procedure_prefix" "is" tokens = some prefixSignature
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "procedure_prefix" tokens = some prefixBodyTokens

theorem prefix_eq_raw_run (file : OriginalFile) (frame : ParserState) (count : Nat)
    (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    prefixImplementation.eval file frame count catalog bodies lengths =
      run file frame count catalog bodies lengths ((List.range' frame.firstProcedureParameter
        (frame.procedures.parameters.length + 1 - frame.firstProcedureParameter)).map (ProcedureBindings.parameter frame.procedures)) frame := by
  unfold prefixImplementation PrefixTree.eval
  split
  · rename_i zero
    exact (run_zero zero).symm
  · exact loop_eq_run ..

/-- On the declared positive worker domain, the executable prefix traverses
the same ordered rows as the semantic window. -/
theorem prefix_eq_run (file : OriginalFile) (frame : ParserState) (count : Nat)
    (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes)
    (first : 0 < frame.firstProcedureParameter) :
    prefixImplementation.eval file frame count catalog bodies lengths =
      run file frame count catalog bodies lengths (formalWindow frame) frame := by
  simpa only [formalWindow, procedureFormalStart, ite_eq_right (Nat.ne_of_gt first)] using
    prefix_eq_raw_run file frame count catalog bodies lengths

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
