module

public import Silver.ScalarCallNativeInputMeaning
public import Silver.ScalarOutputCallArguments

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeArguments
open PackageBindings ScalarAssociations ScalarReadEffects SourceBridge

structure Step where
  after : Nat
  selected : Nat
  named : Bool
  reads : ReadEffect

def invalidStep : Step := ⟨0, 0, false, noReads⟩

inductive Guard | missing | duplicate

def Guard.denote (association : Predicate.ActualAssociation) (seen : FormalSet) : Guard → Bool
  | .missing => decide (association.formal = 0)
  | .duplicate => seen association.formal

def Guard.render : Guard → List String
  | .missing => expectedTokens "Association.Formal = 0"
  | .duplicate => expectedTokens "Seen (Association.Formal)"

structure StepBody where
  first : Guard
  second : Guard

def stepBody : StepBody := ⟨.missing, .duplicate⟩

def StepBody.eval (body : StepBody) (text : Source) (association : Predicate.ActualAssociation)
    (seen : FormalSet) (last : Bool) (read : Nat → Nat → NativeInput.Result) : Step :=
  if body.first.denote association seen || body.second.denote association seen then invalidStep else
    let value := read association.formal association.payloadFirst
    let after := Compose.fixedAfter text value.after (separator last) false
    if after = 0 then invalidStep else ⟨after, association.formal, association.named, value.reads⟩

def StepBody.render (body : StepBody) : List String :=
  expectedTokens "Association : constant Actual_Association := Input_Association (Text, Position, Catalog, Head, First, Last, Ordinal, Named); begin if" ++
    body.first.render ++ expectedTokens "or else" ++ body.second.render ++
    expectedTokens "then return Invalid_Input_Step; end if; declare Value : constant Input_Result := Read_Function_Input (Text, Context, Association.Payload_First, Facts, Catalog, Function_Input (Catalog, Head, Association.Formal), Policy, Initials); After : constant Literal_Position := Take_Token (Text, Value.After, (if Ordinal = Last then Right_Parenthesis else Comma)); begin return (if After = 0 then Invalid_Input_Step else (After, Association.Formal, Association.Named, Value.Reads)); end; end Read_Input_Step;"

def stepHeader := expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Catalog : Function_Catalog; Head : Function_Head; Policy : Input_Policy; Initials : Array_Bindings.Element_Array; First, Last, Ordinal : Functions.Formal_Index; Named : Boolean; Seen : Function_Input_Set) return Input_Step"

structure StepChecked (tokens : List String) : Prop where
  signature : functionHeader "read_input_step" "is" tokens = some stepHeader
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_input_step" tokens = some stepBody.render

def parsedStep (effects : ReadEffects.Context) (step : InputStep ReadExpression) : Step :=
  ⟨step.next, step.arg.selection.formal, step.arg.selection.selector.isSome,
    ReadEffects.complete effects step.arg.input.value.term step.arg.input.value.nested⟩

def stepAt (text : Text) (catalog : Visibility.Catalog) (callee : Callee) (first last position ordinal : Nat)
    (named : Bool) (seen : FormalSet) (final : Bool)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result) : Step :=
  let association := inputAssociation text catalog callee position first last ordinal named
  stepBody.eval text.bytes association seen final (fun slot => read (sourceFormal catalog callee slot))

/-- The source step rejects a missing or repeated selector before touching its
payload. The delimiter following a rejected payload cannot restore success. -/
theorem step_projection (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (g : InputGrammar text.bytes ReadExpression) (effects : ReadEffects.Context)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result)
    (child : ∀ formal p, p ≤ text.bytes.length + 1 →
      read formal p = NativeInput.projected effects (g.read formal p))
    (first last position ordinal : Nat) (named : Bool) (seen : FormalSet) (final : Bool)
    (bounded : position ≤ text.bytes.length + 1) (window : first ≤ ordinal ∧ ordinal ≤ last) :
    stepAt text catalog callee first last position ordinal named seen final read =
      ((readInputStep text catalog callee g.read first last position ordinal named seen final).map
        (parsedStep effects)).getD invalidStep := by
  let assoc := inputAssociation text catalog callee position first last ordinal named
  have original := readSelection_native text catalog callee position first last ordinal named
  change _ = if assoc.formal = 0 then none else some assoc at original
  change stepBody.eval text.bytes assoc seen final (fun slot => read (sourceFormal catalog callee slot)) = _
  cases selected : readSelection text catalog callee position first last ordinal named with
  | none =>
    have absent : assoc.formal = 0 := by
      by_cases zero : assoc.formal = 0
      · exact zero
      · simp [selected, zero] at original
    simp [StepBody.eval, stepBody, Guard.denote, absent, readInputStep, selected]
  | some selection =>
    have present : assoc.formal ≠ 0 := by
      intro absent
      simp [selected, absent] at original
    have same : selection.association = assoc := by simpa [selected, present] using original
    have within := ((readSelection_iff (Nat.le_trans window.1 window.2)).mp selected).bounds bounded window
    rw [← same]
    have positive : selection.formal ≠ 0 := Nat.ne_of_gt within.2.2.1
    cases used : seen selection.formal with
    | true => simp [StepBody.eval, stepBody, Guard.denote, positive, SelectedInput.association, used, readInputStep, selected]
    | false =>
      have value := child (sourceFormal catalog callee selection.formal) selection.payloadFirst within.2.1
      cases got : g.read (sourceFormal catalog callee selection.formal) selection.payloadFirst with
      | none =>
        simp [StepBody.eval, stepBody, Guard.denote, SelectedInput.association, positive, used,
          value, got, NativeInput.projected, NativeInput.invalid, Compose.fixedAfter, readInputStep, selected]
      | some input =>
        by_cases stopped : Compose.fixedAfter text.bytes input.after (separator final) false = 0
        all_goals simp [StepBody.eval, stepBody, Guard.denote, SelectedInput.association, positive, used,
          value, got, NativeInput.projected, NativeInput.parsedResult, readInputStep, selected, stopped, parsedStep]

end Silver.ScalarFunctions.Occurrence.Mixed.NativeArguments
