module

public import Silver.ScalarCallConditionNativeBooleanLeaf
public import Silver.ScalarCallWrittenInputChecks

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarExpression.Native

/-- The physical Boolean return uses the same cursor, selected callee, nested
arguments and watch as the independently read call, including failed calls. -/
theorem boolean_function_fields (file : OriginalFile) (ctx : ParseContext)
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) (facts : ActiveFlow)
    (g : InputGrammar file.prefixBytes ReadExpression)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result)
    (inputs : ∀ formal p, p ≤ file.prefixBytes.length + 1 →
      read formal p = NativeInput.projected ⟨ctx, catalog, policy.watch⟩ (g.read formal p))
    {p : Nat} (bound : p ≤ file.prefixBytes.length + 1) :
    let value := UserCall.implementation.eval file ctx catalog policy.mask policy.watch p .boolean read
    (if value.after = 0 then NativeInput.invalid else ⟨value.after, value.reads⟩) =
      leafProjection ⟨ctx, catalog, policy.watch⟩
        (((flagFunction file ctx catalog policy.mask g).read p).map fun v => ⟨v, facts, facts⟩) := by
  dsimp only
  rw [UserCall.full_projection file ctx catalog policy.mask policy.watch p .boolean g read inputs bound]
  simp only [flagFunction]
  cases parsed : readWrittenCall file.text ctx catalog policy.mask g.read p .boolean with
  | none => rfl
  | some call =>
    have original : WrittenCallAt file.text ctx catalog policy.mask g p .boolean call := (readWrittenCall_iff bound).mp parsed
    have pos : call.args.after ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (original.bounds bound).1)
    simp only [Option.map_some, Option.getD_some, UserCall.parsedCall, pos, ↓reduceIte]
    rfl

/-- The checked grammar asks the declaration checker about the original
call's key on exactly the occurrence table recovered from its arguments. -/
theorem boolean_function_checked {file : OriginalFile} {ctx : ParseContext} {catalog mask}
    {g : InputGrammar file.prefixBytes ReadExpression} (model : ActiveFlow → Flow)
    (bodies : Bodies) (facts : ActiveFlow) {p : Nat} {call : WrittenCall ReadExpression}
    (parsed : readWrittenCall file.text ctx catalog mask g.read p .boolean = some call) :
    let v := flagCallResult file p call
    (checkedRelations (fun _ => flagFunction file ctx catalog mask g) (opaqueOutcomes ctx model bodies)).read facts p =
      some ⟨v, facts, facts⟩ ↔
      checkAt (expressionActualOps (callerAt ctx)) (call.materialize file p .boolean).nested bodies (model facts)
        (call.entry file p .boolean ReadExpression.term).key = some .boolean := by
  dsimp only
  simp only [checkedRelations, flagFunction, parsed, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  let check := checkAt (expressionActualOps (callerAt ctx)) (call.materialize file p .boolean).nested bodies
    (model facts) (call.entry file p .boolean ReadExpression.term).key
  change ((if (call.entry file p .boolean ReadExpression.term).key.kind = .boolean ∧ check = some .boolean
    then some (fun _ : Bool => model facts) else none).map (fun _ => (facts, facts))).bind
    (fun pair => some (⟨flagCallResult file p call, pair.1, pair.2⟩ : ConditionReading)) =
    some ⟨flagCallResult file p call, facts, facts⟩ ↔ check = some .boolean
  by_cases ok : check = some .boolean <;> simp [ok, WrittenCall.entry]

/-- The selected physical function and the checked Boolean grammar return
the same cursor and effects. The declared signature and each reached input
supply the domain checks at the actual call, including nested associations. -/
theorem boolean_function_projection {file : OriginalFile} {ctx : ParseContext}
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) (facts : ActiveFlow)
    (model : ActiveFlow → Flow) {defs packages} (capture : ScalarFunctions.Frame)
    (locals : catalogSignatures catalog.locals ctx.arrayTypes = defs.map Definition.signature)
    (summaries : packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (g : InputGrammar file.prefixBytes ReadExpression) (read : FunctionBindings.Formal → Nat → NativeInput.Result)
    (children : ∀ formal q, q ≤ file.prefixBytes.length + 1 →
      read formal q = NativeInput.projected ⟨ctx, catalog, policy.watch⟩ (g.read formal q))
    {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    (inputs : ∀ f q v, p < q → q ≤ file.prefixBytes.length + 1 → g.At f q v →
      PayloadFacts file (callerAt ctx) q v ∧ v.value.term.check (callerAt ctx)
        (checkAt (expressionActualOps (callerAt ctx)) v.value.nested (selectedBodies catalog defs packages capture))
        (model facts) (formalType f ctx.arrayTypes) = true) :
    let value := UserCall.implementation.eval file ctx catalog policy.mask policy.watch p .boolean read
    (if value.after = 0 then NativeInput.invalid else ⟨value.after, value.reads⟩) =
      leafProjection ⟨ctx, catalog, policy.watch⟩
        ((checkedRelations (fun _ => flagFunction file ctx catalog policy.mask g)
          (opaqueOutcomes ctx model (selectedBodies catalog defs packages capture))).read facts p) := by
  dsimp only
  rw [boolean_function_fields file ctx catalog policy facts g read children bound]
  cases parsed : readWrittenCall file.text ctx catalog policy.mask g.read p .boolean with
  | none => simp [checkedRelations, flagFunction, parsed]
  | some call =>
    have source : WrittenCallAt file.text ctx catalog policy.mask g p .boolean call := (readWrittenCall_iff bound).mp parsed
    have checked := source.check_selected_body start bound valid locals summaries completed capture (model facts) inputs
    rw [source.header.result_type] at checked
    have found := (boolean_function_checked model (selectedBodies catalog defs packages capture) facts parsed).mpr checked
    rw [found]
    simp only [flagFunction, parsed, Option.map_some]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
