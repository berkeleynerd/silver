module

public import Silver.ScalarCallOutputPrefixNative

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Model
open Compose Predicate SourceBridge

inductive Table | readFrame | current

def Table.render : Table → List String
  | .readFrame => ["read_frame"]
  | .current => ["frame"]

def Table.state (readFrame frame : ParserState) : Table → ParserState
  | .readFrame => readFrame
  | .current => frame

inductive Successor | current | next

def Successor.render : Successor → List String
  | .current => ["frame"]
  | .next => ["next"]

def Successor.state (frame next : ParserState) : Successor → ParserState
  | .current => frame
  | .next => next

/-- Each formal selection names its own table. The read frame passed to
the output step and subsequent model calls stays fixed. -/
structure Body where
  limit : Table
  mode : Table
  formal : Table
  skipped : Table
  advanced : Successor

def implementation : Body := ⟨.current, .current, .current, .current, .next⟩

def parameterTokens (table : Table) : List String :=
  table.render ++ expectedTokens ".Procedures.Parameters (Index)"

def recursiveCall (frame : List String) : List String :=
  Silver.Expressions.call "procedure_prefix_model"
    [["text"], ["read_frame"], frame, ["index", "+", "1"], ["declaration_count"], ["catalog"]]

def Body.render (body : Body) : List String :=
  expectedTokens "if Frame.Position = 0 then Invalid_State elsif Index >" ++ body.limit.render ++
    expectedTokens ".Procedures.Parameter_Count then Frame elsif" ++ parameterTokens body.mode ++
    expectedTokens ".Mode /= Procedures.Output then" ++ recursiveCall body.skipped.render ++
    expectedTokens "else (declare Next : constant Parser_State :=" ++
    Silver.Expressions.call "procedure_prefix_step" [["text"], ["read_frame"], ["frame"],
      parameterTokens body.formal, ["declaration_count"], ["catalog"]] ++
    expectedTokens "; begin (if Next.Position = 0 then Invalid_State else" ++
    recursiveCall body.advanced.render ++ [")", ")"]

def Body.eval (body : Body)
    (step : ParserState → ParserState → ProcedureBindings.Formal → Nat → Visibility.Catalog → ParserState)
    (recur : ParserState → ParserState → Nat → Nat → Visibility.Catalog → ParserState)
    (readFrame frame : ParserState) (index count : Nat) (catalog : Visibility.Catalog) : ParserState :=
  if frame.position = 0 then invalidState
  else if index > (body.limit.state readFrame frame).procedures.parameters.length then frame
  else if (ProcedureBindings.parameter (body.mode.state readFrame frame).procedures index).mode ≠ .output then
    recur readFrame (body.skipped.state readFrame frame) (index + 1) count catalog
  else
    let formal := ProcedureBindings.parameter (body.formal.state readFrame frame).procedures index
    let next := step readFrame frame formal count catalog
    if next.position = 0 then invalidState else
      recur readFrame (body.advanced.state frame next) (index + 1) count catalog

def suffix (frame : ParserState) (index : Nat) : List ProcedureBindings.Formal :=
  (List.range' index (frame.procedures.parameters.length + 1 - index)).map
    (ProcedureBindings.parameter frame.procedures)

noncomputable def read (file : OriginalFile) (readFrame frame : ParserState) (index count : Nat)
    (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) : ParserState :=
  run file readFrame count catalog bodies lengths (suffix frame index) frame

private theorem run_failed {file readFrame count catalog bodies lengths formals frame}
    (zero : frame.position = 0) : run file readFrame count catalog bodies lengths formals frame = invalidState := by
  rw [run.eq_def]
  simp only [zero, ↓reduceIte]

private theorem suffix_cons {frame : ParserState} {index : Nat}
    (within : index ≤ frame.procedures.parameters.length) :
    suffix frame index = ProcedureBindings.parameter frame.procedures index :: suffix frame (index + 1) := by
  have n : frame.procedures.parameters.length + 1 - index =
      (frame.procedures.parameters.length + 1 - (index + 1)) + 1 := by omega
  unfold suffix
  rw [n, List.range'_succ, List.map_cons]

/-- The full recursive model is interpreted even when Read_Frame and Frame
have different procedure metadata. A successful output step preserves the
current table, so recursion reads the same remaining formal rows. -/
theorem body_equation (file : OriginalFile) (readFrame frame : ParserState) (index count : Nat)
    (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    read file readFrame frame index count catalog bodies lengths =
      implementation.eval
        (fun r f formal n c => nativeStep file r f formal n c bodies lengths)
        (fun r f i n c => read file r f i n c bodies lengths)
        readFrame frame index count catalog := by
  let formal := ProcedureBindings.parameter frame.procedures index
  let next := nativeStep file readFrame frame formal count catalog bodies lengths
  change run file readFrame count catalog bodies lengths (suffix frame index) frame =
    if frame.position = 0 then invalidState else if index > frame.procedures.parameters.length then frame
    else if formal.mode ≠ .output then
      run file readFrame count catalog bodies lengths (suffix frame (index + 1)) frame
    else if next.position = 0 then invalidState else
      run file readFrame count catalog bodies lengths (suffix next (index + 1)) next
  by_cases zero : frame.position = 0
  · rw [ite_eq_left zero]
    exact run_failed zero
  rw [ite_eq_right zero]
  by_cases done_ : index > frame.procedures.parameters.length
  · rw [ite_eq_left done_]
    have empty : suffix frame index = [] := by
      have n : frame.procedures.parameters.length + 1 - index = 0 := by omega
      simp [suffix, n]
    rw [empty, run, ite_eq_right zero]
  rw [ite_eq_right done_, suffix_cons (Nat.le_of_not_gt done_), run, ite_eq_right zero]
  change (if formal.mode ≠ .output then run file readFrame count catalog bodies lengths (suffix frame (index + 1)) frame
      else run file readFrame count catalog bodies lengths (suffix frame (index + 1)) next) =
    if formal.mode ≠ .output then run file readFrame count catalog bodies lengths (suffix frame (index + 1)) frame
    else if next.position = 0 then invalidState else
      run file readFrame count catalog bodies lengths (suffix next (index + 1)) next
  by_cases skipped : formal.mode ≠ .output
  · simp only [ite_eq_left skipped]
  simp only [ite_eq_right skipped]
  by_cases failed : next.position = 0
  · rw [ite_eq_left failed]
    exact run_failed failed
  rw [ite_eq_right failed]
  obtain ⟨_, row⟩ := nativeStep_source failed
  have preserved := congrArg ParserState.procedures row.fields
  have table : next.procedures = frame.procedures := preserved
  simp only [suffix, table]

theorem entry (file : OriginalFile) (frame : ParserState) (count : Nat)
    (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    prefixImplementation.eval file frame count catalog bodies lengths =
      read file frame frame frame.firstProcedureParameter count catalog bodies lengths :=
  prefix_eq_raw_run file frame count catalog bodies lengths

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Model
