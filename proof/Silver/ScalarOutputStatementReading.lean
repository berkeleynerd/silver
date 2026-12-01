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
  if denied start native then Basic.invalid before else Basic.finish text before (updated text before native)

theorem Op.start_facts (op : Op) (text : Source) (ctx : ParseContext) (scan : BodyScan) :
    (op.start text ctx scan).facts = scan.facts := by cases op <;> rfl

/-- Source and successor for a successful complete output statement. The
observed argument is the same result given to the native arm and its common
closing semicolon. -/
inductive At (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (lengths : ConditionGrammar file.prefixBytes) (before : ApplicationScan)
    (payload : Payload) : ApplicationScan → Prop
  | step (native : NativeText.Result) (present : before.scan.position ≠ 0)
      (chosen : basicKind file.prefixBytes ctx before.scan = payload.op.kind)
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
    (chosen : basicKind file.prefixBytes ctx.model before.scan = payload.op.kind)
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

theorem At.impure {file ctx catalog static lengths before payload after}
    (source : At file ctx catalog static lengths before payload after) : ctx.pure = false := by
  cases source with
  | step _ _ chosen _ _ _ _ =>
    exact Bool.eq_false_iff.mpr (fun pure => pure_excludes _ _ _ _ pure chosen)

theorem At.operand {file ctx catalog static lengths before payload after}
    (source : At file ctx catalog static lengths before payload after) :
    let p := (payload.op.start file.prefixBytes ctx before.scan).position
    let g := (reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) static lengths).integer .allElements before.scan.facts
    file.first ≤ p ∧ p ≤ file.prefixBytes.length + 1 ∧ (textGrammar ctx g .string).At p payload.operand := by
  cases source with
  | step _ _ _ start bounded operand _ => exact ⟨start, bounded, (operand.original bounded).1⟩

/-- Recover both length guards, the checked obligations, and the entire
successful scanner record from admission. Closing the two delimiters leaves
the original facts and writes in place. -/
theorem At.checked {file ctx catalog static lengths before payload after}
    (source : At file ctx catalog static lengths before payload after) :
    (∃ checks, payload.check ctx static (ctx.flow before.scan.facts) = some checks ∧ discharged checks = true) ∧
      after.scan.facts = before.scan.facts ∧
      after.reads = stateUnion before.reads (payload.reads ctx catalog).stateReads ∧
      after.writes = before.writes ∧ after.scan.output = true ∧
      before.scan.position < after.scan.position ∧
      after.scan.position = tokenAfter file.prefixBytes (tokenAfter file.prefixBytes payload.operand.after (.symbol ")")) (.symbol ";") := by
  have impure := source.impure
  cases source with
  | step native _ _ _ bounded operand accepted =>
    have written := operand.original bounded
    let start := payload.op.start file.prefixBytes ctx before.scan
    let raw := updated file.prefixBytes before native
    have allowed : denied start native = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      apply accepted
      simp only [finish, show denied (payload.op.start file.prefixBytes ctx before.scan) native = true from bad,
        ↓reduceIte, Basic.invalid, invalidBody]
    have advanced : before.scan.position < (bodyToken file.prefixBytes raw.scan (.symbol ";")).position := by
      apply Nat.lt_of_not_ge
      intro stalled
      apply accepted
      change (if denied start native then Basic.invalid before else Basic.finish file.prefixBytes before raw).scan.position = 0
      simp only [allowed, Bool.false_eq_true, ↓reduceIte, Basic.finish, stalled, Basic.invalid, invalidBody]
    have finalEq : finish file.prefixBytes before start native =
        {raw with scan := bodyToken file.prefixBytes raw.scan (.symbol ";")} := by
      change (if denied start native then Basic.invalid before else Basic.finish file.prefixBytes before raw) = _
      simp only [allowed, Bool.false_eq_true, ↓reduceIte, Basic.finish, Nat.not_le.mpr advanced]
    have guardFacts : before.scan.facts.path.invalidReachable = false ∧
        fitsLengthSummary before.scan.facts.path (summaryOf native.toExpressionResult) = true := by
      change denied (payload.op.start file.prefixBytes ctx before.scan) native = false at allowed
      simp only [denied, Op.start_facts, Bool.or_eq_false_iff, Bool.not_eq_false'] at allowed
      exact ⟨allowed.1.2, allowed.2⟩
    let flow := ctx.flow before.scan.facts
    let summary := summaryOf native.toExpressionResult
    have inferred : payload.infer ctx static flow = some summary := written.2
    have checked : payload.check ctx static flow = some (obligations ctx static flow payload.operand summary) := by
      rw [Payload.check, inferred]
      change (if ctx.pure || flow.path.invalidReachable || !fitsLengthSummary flow.path summary then none else some _) = _
      simp [impure, flow, summary, guardFacts]
    refine ⟨⟨_, checked, (payload.checked checked).choose_spec.2.2.2.2.2⟩, ?_⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [show finish file.prefixBytes before (payload.op.start file.prefixBytes ctx before.scan) native = _ from finalEq]
    exact ⟨rfl, by simp only [raw, updated, operand.mask], rfl, rfl, advanced,
      by simp only [raw, updated, bodyToken_position, operand.cursor]⟩

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement

