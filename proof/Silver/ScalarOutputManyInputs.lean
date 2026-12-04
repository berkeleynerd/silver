module

public import Silver.ScalarOutputInputStep

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeArguments
open PackageBindings ScalarAssociations ScalarReadEffects SourceBridge

structure Iteration where
  cursor : Nat
  named : Bool
  seen : FormalSet
  reads : ReadEffect

def Iteration.start (position : Nat) : Iteration := ⟨position, false, noFormals, noReads⟩

inductive Update | seen | reads | named | cursor

def Update.render : Update → List String
  | .seen => expectedTokens "Seen := Updated;"
  | .reads => expectedTokens "Reads := Combined;"
  | .named => expectedTokens "Named := Step.Named;"
  | .cursor => expectedTokens "Cursor := Step.After;"

def Update.apply (old : Iteration) (step : Step) (combined : ReadEffect) (current : Iteration) : Update → Iteration
  | .seen => {current with seen := markFormal old.seen step.selected}
  | .reads => {current with reads := combined}
  | .named => {current with named := step.named}
  | .cursor => {current with cursor := step.after}

def updates : List Update := [.seen, .reads, .named, .cursor]

def advance (assignments : List Update) (old : Iteration) (step : Step) (combined : ReadEffect) : Iteration :=
  assignments.foldl (fun current assignment => assignment.apply old step combined current) old

theorem updated (old : Iteration) (step : Step) (combined : ReadEffect) :
    advance updates old step combined = ⟨step.after, step.named, markFormal old.seen step.selected, combined⟩ := rfl

/-- Each iteration reads its next argument at the current cursor. A failed
step drops all accumulated reads, including the watched-object bit. -/
def run (assignments : List Update) (read : Nat → Iteration → Step) (last : Nat) :
    List Nat → Iteration → NativeInput.Result
  | [], _ => NativeInput.invalid
  | ordinal :: rest, state =>
    let step := read ordinal state
    if step.after = 0 then NativeInput.invalid else
      let combined := unionReads state.reads step.reads
      if ordinal = last then ⟨step.after, combined⟩ else
        run assignments read last rest (advance assignments state step combined)

def loopTokens (assignments : List Update) : List String :=
  expectedTokens "Cursor : Literal_Position := Position; Named : Boolean := False; Seen : Function_Input_Set := No_Function_Inputs;" ++
  expectedTokens "Reads : Scalar_Expressions.Read_Effect := Scalar_Expressions.No_Reads;" ++
  expectedTokens "Expected : constant Input_Result := Input_Tail_Model (Text, Context, Position, Facts, Catalog, Head, Policy, Initials, First, Last," ++
  expectedTokens "First, Named, Seen, Reads) with Ghost => Static;" ++
  expectedTokens "begin for Ordinal in First .. Last loop pragma Loop_Invariant (Cursor in Position .. Text'Last + 1);" ++
  expectedTokens "pragma Loop_Invariant (Static => Expected = Input_Tail_Model (Text, Context, Cursor, Facts, Catalog, Head, Policy, Initials, First," ++
  expectedTokens "Last, Ordinal, Named, Seen, Reads));" ++
  expectedTokens "declare Step : constant Input_Step := Read_Input_Step (Text, Context, Cursor, Facts, Catalog, Head, Policy, Initials, First, Last," ++
  expectedTokens "Ordinal, Named, Seen);" ++
  expectedTokens "Tail : constant Input_Result := Input_Tail_Model (Text, Context, Cursor, Facts, Catalog, Head, Policy, Initials, First, Last, Ordinal," ++
  expectedTokens "Named, Seen, Reads) with Ghost => Static;" ++
  expectedTokens "begin if Step.After = 0 then pragma Assert (Static => Expected = Tail and then Tail = Invalid_Input); return Invalid_Input; end if;" ++
  expectedTokens "declare Combined : constant Scalar_Expressions.Read_Effect := Scalar_Expressions.Union_Reads (Reads, Step.Reads);" ++
  expectedTokens "begin if Ordinal = Last then pragma Assert (Static => Tail = (Step.After, Combined)); return (Step.After, Combined); end if;" ++
  expectedTokens "declare Updated : constant Function_Input_Set := Mark_Input (Seen, Step.Selected);" ++
  expectedTokens "Next : constant Input_Result := Input_Tail_Model (Text, Context, Step.After, Facts, Catalog, Head, Policy, Initials, First, Last," ++
  expectedTokens "Ordinal + 1, Step.Named, Updated, Combined) with Ghost => Static;" ++
  expectedTokens "begin pragma Assert (Static => Tail = Next);" ++
    assignments.flatMap Update.render ++ expectedTokens "end; end; end; end loop; return Invalid_Input; end Read_Many_Inputs;"

def loopHeader := expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Catalog : Function_Catalog; Head : Function_Head; Policy : Input_Policy; Initials : Array_Bindings.Element_Array; First, Last : Functions.Formal_Index) return Input_Result"

structure LoopChecked (tokens : List String) : Prop where
  markHeader : functionHeader "mark_input" "is" tokens = some (expectedTokens "(Seen : Function_Input_Set; Slot : Functions.Formal_Index) return Function_Input_Set")
  markBody : expressionDeclaration "mark_input" tokens = some (expectedTokens "Seen with delta Slot => True", [])
  signature : functionHeader "read_many_inputs" "is" tokens = some loopHeader
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_many_inputs" tokens = some (loopTokens updates)

def parsedInputs (effects : ReadEffects.Context) (accumulated : ReadEffect) (result : Inputs ReadExpression) :
    NativeInput.Result :=
  ⟨result.after, (result.written.map fun arg => ReadEffects.complete effects arg.input.value.term arg.input.value.nested).foldl
    unionReads accumulated⟩

def loopStep (text : Text) (catalog : Visibility.Catalog) (callee : Callee) (first last : Nat)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result) (ordinal : Nat) (state : Iteration) : Step :=
  stepAt text catalog callee first last state.cursor ordinal state.named state.seen (decide (ordinal = last)) read

private theorem prepend_projection (effects : ReadEffects.Context) (accumulated : ReadEffect)
    (step : InputStep ReadExpression) (tail : Option (Inputs ReadExpression)) :
    (tail.map (parsedInputs effects (unionReads accumulated (parsedStep effects step).reads))).getD NativeInput.invalid =
      ((tail.bind (fun items => some ⟨step.arg :: items.written, items.after⟩)).map
        (parsedInputs effects accumulated)).getD NativeInput.invalid := by
  cases tail with
  | none => simp only [Option.bind_none, Option.map_none, Option.getD_none]
  | some items =>
    simp only [Option.bind_some, Option.map_some, Option.getD_some, parsedInputs, parsedStep,
      List.map_cons, List.foldl_cons]

/-- After any accepted prefix, the native loop returns both the original last
cursor and the union of the incoming reads with every remaining actual's reads.
The equality also covers a rejected argument or delimiter after earlier successes. -/
theorem loop_projection (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (g : InputGrammar text.bytes ReadExpression) (effects : ReadEffects.Context)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result)
    (child : ∀ formal p, p ≤ text.bytes.length + 1 →
      read formal p = NativeInput.projected effects (g.read formal p))
    (first last : Nat) (remaining ordinal : Nat) (state : Iteration)
    (window : first ≤ ordinal) (endAt : ordinal + remaining = last)
    (bounded : state.cursor ≤ text.bytes.length + 1) :
    run updates (loopStep text catalog callee first last read) last (List.range' ordinal (remaining + 1)) state =
      ((readInputList text catalog callee g.read first last (List.range' ordinal (remaining + 1))
        state.cursor state.named state.seen).map (parsedInputs effects state.reads)).getD NativeInput.invalid := by
  induction remaining generalizing ordinal state with
  | zero =>
    have atEnd : ordinal = last := by omega
    subst ordinal
    have projected := step_projection text catalog callee g effects read child first last state.cursor last
      state.named state.seen true bounded ⟨window, Nat.le_refl _⟩
    have single : List.range' last (0 + 1) = [last] := rfl
    rw [single, run, readInputList]
    simp only [loopStep, decide_true, List.isEmpty_nil, ite_true]
    rw [projected]
    cases parsed : readInputStep text catalog callee g.read first last state.cursor last state.named state.seen true with
    | none => rfl
    | some step =>
      have source := (readInputStep_iff bounded ⟨window, Nat.le_refl _⟩).mp parsed
      have span := source.bounds bounded ⟨window, Nat.le_refl _⟩
      have nonzero : step.next ≠ 0 := by omega
      simp [parsedStep, nonzero, parsedInputs, readInputList]
  | succ remaining ih =>
    have earlier : ordinal ≠ last := by omega
    let tail := List.range' (ordinal + 1) (remaining + 1)
    have cons : List.range' ordinal (remaining + 1 + 1) = ordinal :: tail := rfl
    have more : tail.isEmpty = false := rfl
    have projected := step_projection text catalog callee g effects read child first last state.cursor ordinal
      state.named state.seen false bounded ⟨window, by omega⟩
    have native : loopStep text catalog callee first last read ordinal state =
        ((readInputStep text catalog callee g.read first last state.cursor ordinal state.named state.seen false).map
          (parsedStep effects)).getD invalidStep := by
      simpa only [loopStep, decide_eq_false earlier] using projected
    rw [cons, run, readInputList, more, native]
    cases parsed : readInputStep text catalog callee g.read first last state.cursor ordinal state.named state.seen false with
    | none => rfl
    | some step =>
      have source := (readInputStep_iff bounded ⟨window, by omega⟩).mp parsed
      have span := source.bounds bounded ⟨window, by omega⟩
      have nonzero : (parsedStep effects step).after ≠ 0 := by change step.next ≠ 0; omega
      let combined := unionReads state.reads (parsedStep effects step).reads
      let next : Iteration := ⟨step.next, step.arg.selection.selector.isSome,
        markFormal state.seen step.arg.selection.formal, combined⟩
      have rest := ih (ordinal + 1) next (by omega) (by omega) span.2.2.2
      simp only [Option.map_some, Option.getD_some, ite_eq_right nonzero, ite_eq_right earlier,
        updated, Option.bind_eq_bind, Option.bind_some]
      change run updates (loopStep text catalog callee first last read) last tail next =
        ((readInputList text catalog callee g.read first last tail next.cursor next.named next.seen).bind
          (fun items => some ⟨step.arg :: items.written, items.after⟩) |>.map (parsedInputs effects state.reads)).getD _
      rw [rest]
      exact prepend_projection effects state.reads step
        (readInputList text catalog callee g.read first last tail next.cursor next.named next.seen)

end Silver.ScalarFunctions.Occurrence.Mixed.NativeArguments
