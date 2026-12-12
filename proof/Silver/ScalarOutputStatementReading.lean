module

public import Silver.ScalarOutputStatementPayload

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Predicate Compose Initializers PackageBindings ApplicationPackages ScalarReadEffects

/-- The source reader returns the original String, its occurrence table and
the length computed in the incoming flow. -/
def readOperand {text : Source} (ctx : ParseContext) (g : Grammar text IntegerOperand)
    (static : Bodies) (flow : Flow) (p : Nat) : Option (Parsed TextReading × LengthSummary) := do
  let parsed ← (textGrammar ctx g .string).read p
  let summary ← parsed.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx)
    (checkAt (expressionActualOps (callerAt ctx)) parsed.value.entries static) flow
  return (parsed, summary)

def Payload.reads (payload : Payload) (ctx : ParseContext) (catalog : Visibility.Catalog) : ReadEffect :=
  let origin : ReadEffects.Context := ⟨ctx, catalog, none⟩
  unionReads (ReadEffects.text origin payload.operand.value.term.term)
    (ReadEffects.collect (payload.operand.value.entries.map (ReadEffects.arguments origin)))

/-- Only the fields consumed by the output arm cross the operand boundary.
The source read retains all four length fields and every nested read. -/
structure OperandAt {text : Source} (ctx : ParseContext) (g : Grammar text IntegerOperand)
    (catalog : Visibility.Catalog) (static : Bodies) (flow : Flow) (p : Nat)
    (payload : Payload) (native : NativeText.Result) : Prop where
  reading : readOperand ctx g static flow p = some (payload.operand, summaryOf native.toExpressionResult)
  cursor : native.after = payload.operand.after
  mask : native.reads = payload.reads ctx catalog

theorem OperandAt.original {text : Source} {ctx : ParseContext} {g : Grammar text IntegerOperand}
    {catalog static flow p payload native} (source : OperandAt ctx g catalog static flow p payload native)
    (bounded : p ≤ text.length + 1) :
    (textGrammar ctx g .string).At p payload.operand ∧
      payload.infer ctx static flow = some (summaryOf native.toExpressionResult) := by
  obtain ⟨parsed, written, next⟩ := Option.bind_eq_some_iff.mp source.reading
  obtain ⟨summary, inferred, answer⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj answer)
  exact ⟨((textGrammar ctx g .string).recognizes bounded).mp written, inferred⟩

def finish (text : Source) (before : ApplicationScan) (start : BodyScan) (native : NativeText.Result) :
    ApplicationScan :=
  if denied start native then Basic.invalid before else Basic.finish text before (updated text before start native)

theorem finish_success {text before start native}
    (accepted : (finish text before start native).scan.position ≠ 0) :
    let raw := updated text before start native
    denied start native = false ∧ before.scan.position < (bodyToken text raw.scan (.symbol ";")).position ∧
      finish text before start native = {raw with scan := bodyToken text raw.scan (.symbol ";")} := by
  dsimp only
  unfold finish at accepted ⊢
  cases allowed : denied start native with
  | true => exact False.elim (accepted (by rw [allowed]; rfl))
  | false =>
    simp only [allowed, Bool.false_eq_true, ↓reduceIte, Basic.finish] at accepted ⊢
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i advanced
      exact ⟨True.intro, Nat.lt_of_not_ge advanced, by rw [ite_eq_right advanced]⟩

theorem Op.start_facts (op : Op) (text : Source) (ctx : ParseContext) (scan : BodyScan) :
    (op.start text ctx scan).facts = scan.facts := by cases op <;> rfl

/-- Source and successor for a successful complete output statement. The
observed argument is the same result given to the native arm and its common
closing semicolon. -/
inductive At (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (lengths : ConditionGrammar file.prefixBytes) (before : ApplicationScan)
    (payload : Payload) : ApplicationScan → Prop
  | step (native : NativeText.Result) (present : before.scan.position ≠ 0)
      (chosen : Basic.kind file.prefixBytes ctx before.scan = payload.op.kind)
      (start : file.first ≤ (payload.op.start file.prefixBytes ctx before.scan).position)
      (bounded : (payload.op.start file.prefixBytes ctx before.scan).position ≤ file.prefixBytes.length + 1)
      (operand : OperandAt ctx
        ((reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) static lengths).integer .allElements before.scan.facts)
        catalog static (ctx.flow before.scan.facts)
        (payload.op.start file.prefixBytes ctx before.scan).position payload native)
      (accepted : (finish file.prefixBytes before (payload.op.start file.prefixBytes ctx before.scan) native).scan.position ≠ 0) :
      At file ctx catalog static lengths before payload
        (finish file.prefixBytes before (payload.op.start file.prefixBytes ctx before.scan) native)

/-- The caller supplies the operand correspondence at exactly the invocation
chosen by Basic_Body. The positive native successor supplies all outer guards. -/
theorem At.of_dispatch {file : OriginalFile} {ctx : Predicate.Native.Context} {catalog static lengths before}
    {payload : Payload} {assignments : Assignments.Native.Readers file.prefixBytes} {read : Reader}
    {other : BasicKind → Basic.Outcome}
    (present : before.scan.position ≠ 0)
    (chosen : Basic.kind file.prefixBytes ctx.model before.scan = payload.op.kind)
    (start : file.first ≤ (payload.op.start file.prefixBytes ctx.model before.scan).position)
    (bounded : (payload.op.start file.prefixBytes ctx.model before.scan).position ≤ file.prefixBytes.length + 1)
    (operand : let atArg := payload.op.start file.prefixBytes ctx.model before.scan
      OperandAt ctx.model
        ((reachedSource file ctx.model catalog ⟨0, 0⟩ (fun f => ctx.model.flow f) static lengths).integer
          .allElements before.scan.facts) catalog static (ctx.model.flow before.scan.facts)
        atArg.position payload (read ctx.model atArg.position atArg.facts catalog))
    (accepted : (dispatch file.prefixBytes ctx catalog assignments read before other).scan.position ≠ 0) :
    At file ctx.model catalog static lengths before payload (dispatch file.prefixBytes ctx catalog assignments read before other) := by
  have equation := selected (catalog := catalog) (assignments := assignments) (read := read) (other := other)
    payload.op present chosen
  change dispatch _ _ _ _ _ _ _ = finish _ _ _ _ at equation
  rw [equation] at accepted ⊢
  exact .step _ present chosen start bounded operand accepted

theorem At.outputAllowed {file ctx catalog static lengths before payload after}
    (source : At file ctx catalog static lengths before payload after) : ctx.outputAllowed = true := by
  cases source with
  | step _ _ chosen _ _ _ _ =>
    exact (payload.op.selected chosen).1

/-- A successful direct output records exactly the selected operation, the
invalid-input path risk and all three projections of the operand's reads. -/
theorem At.effects {file ctx catalog static lengths before payload after}
    (source : At file ctx catalog static lengths before payload after) :
    after.scan.directUses = before.scan.directUses.set payload.op.operation true ∧
      after.scan.calledUses = before.scan.calledUses ∧
      after.scan.outputOnInvalid = (before.scan.outputOnInvalid || before.scan.facts.path.invalidReachable) ∧
      after.watchedObject = (before.watchedObject || (payload.reads ctx catalog).watchedObject) ∧
      after.queriesValidity = (before.queriesValidity || (payload.reads ctx catalog).queriesValidity) := by
  cases source with
  | step native _ chosen _ _ operand accepted =>
    rw [(finish_success accepted).2.2]
    have selected := (payload.op.selected chosen).2
    refine ⟨?_, rfl, rfl, ?_, ?_⟩
    · change before.scan.directUses.set (Basic.outputOperation (Basic.lineAfter file.prefixBytes ctx before.scan)) true = _
      rw [selected]
    · change (before.watchedObject || native.reads.watchedObject) = _
      rw [operand.mask]
    · change (before.queriesValidity || native.reads.queriesValidity) = _
      rw [operand.mask]

theorem At.callees {file ctx catalog static lengths before payload after}
    (source : At file ctx catalog static lengths before payload after) :
    after.directCallees = unionCallees before.directCallees (payload.reads ctx catalog).directCallees := by
  cases source with
  | step native _ _ _ _ operand accepted =>
    rw [(finish_success accepted).2.2]
    change unionCallees before.directCallees native.reads.directCallees = _
    rw [operand.mask]

theorem At.operand {file ctx catalog static lengths before payload after}
    (source : At file ctx catalog static lengths before payload after) :
    let p := (payload.op.start file.prefixBytes ctx before.scan).position
    let g := (reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) static lengths).integer .allElements before.scan.facts
    file.first ≤ p ∧ p ≤ file.prefixBytes.length + 1 ∧ (textGrammar ctx g .string).At p payload.operand := by
  cases source with
  | step _ _ _ start bounded operand _ => exact ⟨start, bounded, (operand.original bounded).1⟩

/-- Admission supplies the operand cursor, length check and original
obligations. Closing the delimiters retains the incoming facts and writes. -/
theorem At.checked {file ctx catalog static lengths before payload after}
    (source : At file ctx catalog static lengths before payload after) :
    (∃ checks, payload.check ctx static (ctx.flow before.scan.facts) = some checks ∧ discharged checks = true) ∧
      after.scan.facts = before.scan.facts ∧
      after.reads = stateUnion before.reads (payload.reads ctx catalog).stateReads ∧
      after.writes = before.writes ∧ after.scan.output = true ∧
      before.scan.position < after.scan.position ∧
      after.scan.position = tokenAfter file.prefixBytes (tokenAfter file.prefixBytes payload.operand.after (.symbol ")")) (.symbol ";") := by
  have enabled := source.outputAllowed
  cases source with
  | step native _ _ _ bounded operand accepted =>
    have written := operand.original bounded
    obtain ⟨allowed, advanced, finalEq⟩ := finish_success accepted
    have lengthFits : fitsLengthSummary before.scan.facts.path (summaryOf native.toExpressionResult) = true := by
      simp only [denied, Op.start_facts, Bool.or_eq_false_iff, Bool.not_eq_false'] at allowed
      exact allowed.2
    let flow := ctx.flow before.scan.facts
    let summary := summaryOf native.toExpressionResult
    have inferred : payload.infer ctx static flow = some summary := written.2
    have checked : payload.check ctx static flow = some (obligations ctx static flow payload.operand summary) := by
      rw [Payload.check, inferred]
      change (if !ctx.outputAllowed || !fitsLengthSummary flow.path summary then none else some _) = _
      simp [enabled, flow, summary, lengthFits]
    refine ⟨⟨_, checked, (payload.checked checked).choose_spec.2.2.2.2⟩, ?_⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [show finish file.prefixBytes before (payload.op.start file.prefixBytes ctx before.scan) native = _ from finalEq]
    refine ⟨rfl, ?_, ?_, rfl, advanced, ?_⟩
    · simp only [updated, ApplicationScan.withReadEffect, unionReads, ApplicationScan.readEffect, operand.mask]
    · simp only [updated, ApplicationScan.withReadEffect]
    · simp only [updated, bodyToken_position, operand.cursor]

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement

