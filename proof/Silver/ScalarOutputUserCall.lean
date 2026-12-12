module

public import Silver.ScalarOutputManyInputs
public import Silver.ProtectedGetterHead

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.UserCall
open PackageBindings ScalarAssociations ScalarReadEffects ScalarExpression.Native SourceBridge NativeArguments

inductive Guard | wrongResult | packageEffects | window | parameterModes

def Guard.render : Guard → List String
  | .wrongResult => expectedTokens "Item.Result_Kind /= Expected_Kind or else Scalars.Is_Empty (Item.Result_Bounds)"
  | .packageEffects => (expectedTokens "Head.Origin = Library_Function and then (Catalog.Library_Info.Routines (Head.Library_Id).May_Write /= Packages.Empty_State_Set or else not" ++
    expectedTokens "Packages.Within (Catalog.Library_Info.Routines (Head.Library_Id).May_Read, Catalog.Library_Info.State_Count))")
  | .window => (expectedTokens "Start <= Position or else Item.Formal_First = 0 or else Item.Formal_First > Limit or else Item.Count > Limit - Item.Formal_First + 1 or else" ++
    expectedTokens "not Group_Contains (Text, Start, Matching_Close)")
  | .parameterModes => expectedTokens "Head.Origin = Library_Function and then not Library_Inputs_Valid (Catalog, Item.Formal_First, Last)"

def Guard.denote (text : Source) (catalog : Visibility.Catalog) (callee : Callee)
    (kind : FunctionBindings.ScalarKind) (position start : Nat) : Guard → Bool
  | .wrongResult => decide ((sourceSignature catalog callee).resultKind ≠ kind) || (sourceSignature catalog callee).resultBounds.isEmpty
  | .packageEffects => !functionEffectsAllowed catalog callee
  | .window =>
    let item := sourceSignature catalog callee
    let limit := inputLimit catalog callee
    decide (start ≤ position ∨ item.formalFirst = 0 ∨ limit < item.formalFirst ∨ limit - item.formalFirst + 1 < item.count)
      || !GroupScan.contains text start .matchingClose
  | .parameterModes => !inputModes catalog callee (sourceSignature catalog callee).formalFirst (sourceSignature catalog callee).count

structure Body where
  result : Guard
  effects : Guard
  bounds : Guard
  modes : Guard

def implementation : Body := ⟨.wrongResult, .packageEffects, .window, .parameterModes⟩

def Body.render (body : Body) : List String :=
  (expectedTokens "Head : constant Function_Head := Call_Function_Head (Text, Context, Catalog, Position, Policy.Mask, Protected_Getter); begin if Head.Origin = No_Function then" ++
    expectedTokens "return Scalar_Expressions.Invalid; end if; declare Item : constant Functions.Signature := Function_Signature (Catalog, Head); Limit :" ++
    expectedTokens "constant Functions.Formal_Count := Input_Limit (Catalog, Head); Start : constant Literal_Position := Take_Token (Text, Head.After," ++
    expectedTokens "Left_Parenthesis); Last : Functions.Formal_Index; begin if") ++
    body.result.render ++ expectedTokens "then return Scalar_Expressions.Invalid; elsif" ++
    body.effects.render ++ (expectedTokens "then return Scalar_Expressions.Invalid; elsif Item.Count = 0 then return (if Start /= 0 then Scalar_Expressions.Invalid else Call_Value" ++
    expectedTokens "(Catalog, Head, Policy.Watch, (Head.After, Scalar_Expressions.No_Reads))); elsif") ++
    body.bounds.render ++ expectedTokens "then return Scalar_Expressions.Invalid; end if; Last := Item.Formal_First + Item.Count - 1; if" ++
    body.modes.render ++ (expectedTokens "then return Scalar_Expressions.Invalid; end if; if Item.Count = 1 then declare Step : constant Input_Step := Read_Input_Step (Text, Context," ++
    expectedTokens "Start, Facts, Catalog, Head, Policy, Initials, Last, Last, Last, False, No_Function_Inputs); begin return Call_Value (Catalog, Head," ++
    expectedTokens "Policy.Watch, (Step.After, Step.Reads)); end; end if; return Call_Value (Catalog, Head, Policy.Watch, Read_Many_Inputs (Text, Context, Start," ++
    expectedTokens "Facts, Catalog, Head, Policy, Initials, Item.Formal_First, Last)); end; end Read_User_Call;")

def header := (expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Catalog : Function_Catalog; Expected_Kind :" ++
    expectedTokens "Functions.Scalar_Kind; Policy : Input_Policy; Initials : Array_Bindings.Element_Array; Protected_Getter : Boolean := False) return Scalar_Expressions.Expression_Result")

structure Checked (tokens : List String) : Prop where
  signature : functionHeader "read_user_call" "is" tokens = some header
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_user_call" tokens = some implementation.render

/-- Every rejecting guard precedes its continuation in the original function.
The zero-argument branch is selected before the active-window and mode checks. -/
def Body.opening (body : Body) (text : Source) (catalog : Visibility.Catalog) (callee : Callee)
    (kind : FunctionBindings.ScalarKind) (position nameAfter : Nat) : Option CallOpening :=
  let start := Compose.fixedAfter text nameAfter "(" false
  let item := sourceSignature catalog callee
  let denied := Guard.denote text catalog callee kind position start
  if denied body.result then none else if denied body.effects then none else
    if item.count = 0 then
      if start ≠ 0 then none else some CallOpening.bare
    else if denied body.bounds then none else if denied body.modes then none else
      some (CallOpening.inputs start item.formalFirst item.count)

theorem opening_eq (text : Source) (catalog : Visibility.Catalog) (callee : Callee)
    (kind : FunctionBindings.ScalarKind) (position nameAfter : Nat) :
    implementation.opening text catalog callee kind position nameAfter =
      if ResultAllowed catalog callee kind then readOpening text catalog callee position nameAfter else none := by
  let item := sourceSignature catalog callee
  let start := Compose.fixedAfter text nameAfter "(" false
  let limit := inputLimit catalog callee
  change (if decide (item.resultKind ≠ kind) || item.resultBounds.isEmpty then none else
      if !functionEffectsAllowed catalog callee then none else if item.count = 0 then
        if start ≠ 0 then none else some CallOpening.bare
      else if decide (start ≤ position ∨ item.formalFirst = 0 ∨ limit < item.formalFirst ∨ limit - item.formalFirst + 1 < item.count)
          || !GroupScan.contains text start .matchingClose then none
      else if !inputModes catalog callee item.formalFirst item.count then none else some (CallOpening.inputs start item.formalFirst item.count)) =
    (if item.resultKind = kind ∧ item.resultBounds.isEmpty = false ∧ functionEffectsAllowed catalog callee = true then
      if item.count = 0 then if start = 0 then some CallOpening.bare else none
      else if position < start ∧ (0 < item.formalFirst ∧ item.formalFirst ≤ limit ∧ item.count ≤ limit - item.formalFirst + 1 ∧
          inputModes catalog callee item.formalFirst item.count = true) ∧ GroupScan.contains text start .matchingClose = true then
        some (CallOpening.inputs start item.formalFirst item.count) else none
      else none)
  split <;> split <;> grind

def oneInput (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result) (start slot : Nat) : NativeInput.Result :=
  let step := stepAt text catalog callee slot slot start slot false noFormals true read
  ⟨step.after, step.reads⟩

def arguments (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result) (nameAfter : Nat) : CallOpening → NativeInput.Result
  | .bare => ⟨nameAfter, noReads⟩
  | .inputs start first count =>
    let last := first + count - 1
    if count = 1 then oneInput text catalog callee read start last else
      run updates (loopStep text catalog callee first last read) last (List.range' first count) (.start start)

theorem arguments_projection (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (g : InputGrammar text.bytes ReadExpression) (effects : ReadEffects.Context)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result)
    (child : ∀ formal p, p ≤ text.bytes.length + 1 → read formal p = NativeInput.projected effects (g.read formal p))
    {position nameAfter opening} (opened : OpeningAt text.bytes catalog callee position nameAfter opening)
    (bounded : nameAfter ≤ text.bytes.length + 1) :
    arguments text catalog callee read nameAfter opening =
      ((readArguments text catalog callee g.read nameAfter opening).map (parsedInputs effects noReads)).getD NativeInput.invalid := by
  have bound := opened.bounds bounded
  cases opening with
  | bare => rfl
  | inputs start first count =>
    obtain ⟨_, valid, _, positive, _⟩ := bound
    cases count with
    | zero => contradiction
    | succ more =>
      cases more with
      | zero =>
        have projected := step_projection text catalog callee g effects read child first first start first
          false noFormals true valid ⟨Nat.le_refl _, Nat.le_refl _⟩
        have stop : first + 1 - 1 = first := by omega
        simp only [arguments, oneInput, stop, ite_true, readArguments, List.range'_succ, List.range'_zero,
          readInputList, List.isEmpty_nil, projected]
        cases got : readInputStep text catalog callee g.read first first start first false noFormals true with
        | none => rfl
        | some step =>
          have canonical : (ReadEffects.complete effects step.arg.input.value.term step.arg.input.value.nested).Canonical :=
            unionReads_canonical _ _
          simp [parsedStep, parsedInputs, unionReads_empty_left _ canonical]
      | succ more =>
        have last : first + (more + 1 + 1) - 1 = first + (more + 1) := by omega
        have many : more + 1 + 1 ≠ 1 := by omega
        simp only [arguments, ite_eq_right many, readArguments, last]
        exact loop_projection text catalog callee g effects read child first (first + (more + 1))
          (more + 1) first (.start start) (Nat.le_refl _) rfl valid

def Body.head (body : Body) (text : Text) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (position : Nat) (kind : FunctionBindings.ScalarKind) (protectedGetter : Bool := false) : Option Header :=
  (Packages.ProtectedObjects.Resolution.GetterHead.implementation.eval text ctx catalog position mask protectedGetter).bind fun (callee, after) =>
    (body.opening text.bytes catalog callee kind position after).map fun opening => ⟨callee, after, opening⟩

theorem head_eq (text : Text) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (position : Nat) (kind : FunctionBindings.ScalarKind) :
    implementation.head text ctx catalog mask position kind = readHeader text ctx catalog mask position kind := by
  unfold Body.head readHeader
  rw [Packages.ProtectedObjects.Resolution.GetterHead.ordinary]
  cases resolved : Visibility.readHead text ctx catalog mask position with
  | none => rfl
  | some pair =>
    rcases pair with ⟨callee, after⟩
    simp only [Option.bind_some, opening_eq]
    split <;> rfl

def returned (catalog : Visibility.Catalog) (watch : WatchedObject) (callee : Callee)
    (kind : FunctionBindings.ScalarKind) (input : NativeInput.Result) : FullResult :=
  OutputReadEffects.callBody.eval OutputReadEffects.modelCalls
    ⟨catalog, watch, ⟨0, 0⟩, kind, false, some callee, input.after, input.reads⟩

def Body.eval (body : Body) (file : OriginalFile) (ctx : Predicate.ParseContext)
    (catalog : Visibility.Catalog) (mask : NameSpan) (watch : WatchedObject) (position : Nat)
    (kind : FunctionBindings.ScalarKind) (read : FunctionBindings.Formal → Nat → NativeInput.Result)
    (protectedGetter : Bool := false) : FullResult :=
  match body.head file.text ctx catalog mask position kind protectedGetter with
  | none => fullInvalid
  | some head => returned catalog watch head.callee kind (arguments file.text catalog head.callee read head.nameAfter head.opening)

def parsedCall (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (watch : WatchedObject) (position : Nat) (kind : FunctionBindings.ScalarKind) (call : WrittenCall ReadExpression) : FullResult :=
  let original := call.materialize file position kind
  ⟨⟨call.args.after, (sourceSignature catalog call.header.callee).resultBounds, 1, false⟩,
    ReadEffects.complete ⟨ctx, catalog, watch⟩ original.term original.nested⟩

/-- The complete native result is determined on success and failure at every
bounded original cursor. This includes package reads at a nonstate watch and
all actual reads accumulated before the single successful return. -/
theorem full_projection (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (watch : WatchedObject) (position : Nat) (kind : FunctionBindings.ScalarKind)
    (g : InputGrammar file.prefixBytes ReadExpression) (read : FunctionBindings.Formal → Nat → NativeInput.Result)
    (child : ∀ formal p, p ≤ file.prefixBytes.length + 1 →
      read formal p = NativeInput.projected ⟨ctx, catalog, watch⟩ (g.read formal p))
    (bounded : position ≤ file.prefixBytes.length + 1) :
    implementation.eval file ctx catalog mask watch position kind read =
      ((readWrittenCall file.text ctx catalog mask g.read position kind).map (parsedCall file ctx catalog watch position kind)).getD fullInvalid := by
  unfold Body.eval readWrittenCall
  rw [head_eq]
  cases chosen : readHeader file.text ctx catalog mask position kind with
  | none => rfl
  | some head =>
    have source := (readHeader_iff bounded).mp chosen
    have extent := head_bounds bounded source.head
    have inputs := arguments_projection file.text catalog head.callee g ⟨ctx, catalog, watch⟩ read child source.opening extent.2
    dsimp only
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [inputs]
    cases accepted : readArguments file.text catalog head.callee g.read head.nameAfter head.opening with
    | none =>
      change returned catalog watch head.callee kind NativeInput.invalid = fullInvalid
      simp only [returned, OutputReadEffects.call_denotation, NativeInput.invalid, ite_true]
    | some args =>
      have call : WrittenCallAt file.text ctx catalog mask g position kind ⟨head, args⟩ :=
        ⟨source, (readArguments_iff source.opening extent.2).mp accepted⟩
      exact call.full_call_value bounded watch

noncomputable def grammar (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (mode : ScalarExpression.ArrayReadMode) (facts : Predicate.ActiveFlow)
    (model : Predicate.ActiveFlow → Predicate.Flow) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    InputGrammar file.prefixBytes ReadExpression :=
  ((reachedSource file ctx catalog mask model bodies lengths).atFlow ctx mask model bodies facts).input mode

noncomputable def read (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (facts : Predicate.ActiveFlow) (model : Predicate.ActiveFlow → Predicate.Flow)
    (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) (position : Nat) (kind : FunctionBindings.ScalarKind) :
    FullResult :=
  implementation.eval file ctx catalog policy.mask policy.watch position kind
    (NativeInput.implementation.eval (NativeInput.callsAt file ctx catalog policy facts model bodies lengths))

/-- Instantiate the typed input with the complete source grammar at the
original incoming flow, mask and recursive array mode. -/
theorem reached_projection (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (facts : Predicate.ActiveFlow) (model : Predicate.ActiveFlow → Predicate.Flow)
    (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) (position : Nat) (kind : FunctionBindings.ScalarKind)
    (bounded : position ≤ file.prefixBytes.length + 1) :
    read file ctx catalog policy facts model bodies lengths position kind =
      ((readWrittenCall file.text ctx catalog policy.mask
        (grammar file ctx catalog policy.mask policy.mode facts model bodies lengths).read position kind).map
        (parsedCall file ctx catalog policy.watch position kind)).getD fullInvalid := by
  exact full_projection file ctx catalog policy.mask policy.watch position kind _ _
    (fun _ _ bound => NativeInput.reached_projection bound) bounded

private theorem project_watch (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (old watch : WatchedObject) (position : Nat) (kind : FunctionBindings.ScalarKind)
    (source : Option (WrittenCall ReadExpression)) :
    let first := (source.map (parsedCall file ctx catalog old position kind)).getD fullInvalid
    let second := (source.map (parsedCall file ctx catalog watch position kind)).getD fullInvalid
    second.toResult = first.toResult ∧ second.reads.stateReads = first.reads.stateReads := by
  cases source with
  | none => simp only [Option.map_none, Option.getD_none, and_self, eq_self]
  | some call =>
    simp only [Option.map_some, Option.getD_some, parsedCall]
    let original := call.materialize file position kind
    exact ⟨trivial, ReadEffects.complete_watch ⟨ctx, catalog, old⟩ watch original.term original.nested⟩

theorem watch_independent (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (facts : Predicate.ActiveFlow) (model : Predicate.ActiveFlow → Predicate.Flow)
    (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) (position : Nat) (kind : FunctionBindings.ScalarKind)
    (watch : WatchedObject) (bounded : position ≤ file.prefixBytes.length + 1) :
    let first := read file ctx catalog policy facts model bodies lengths position kind
    let second := read file ctx catalog {policy with watch} facts model bodies lengths position kind
    second.toResult = first.toResult ∧ second.reads.stateReads = first.reads.stateReads := by
  dsimp only
  rw [reached_projection file ctx catalog policy facts model bodies lengths position kind bounded,
    reached_projection file ctx catalog {policy with watch} facts model bodies lengths position kind bounded]
  exact project_watch file ctx catalog policy.watch watch position kind _

end Silver.ScalarFunctions.Occurrence.Mixed.UserCall
