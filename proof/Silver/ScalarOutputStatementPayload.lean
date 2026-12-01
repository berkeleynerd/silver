module

public import Silver.ScalarOutputTextStatements
public import Silver.ScalarCallReadEffectCalls

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Predicate Compose Initializers Packages ExpressionFunctions ReadEffects

structure Payload where
  op : Op
  operand : Parsed TextReading

def Payload.infer (value : Payload) (ctx : ParseContext) (bodies : Bodies) (flow : Flow) : Option LengthSummary :=
  value.operand.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx)
    (checkAt (expressionActualOps (callerAt ctx)) value.operand.value.entries bodies) flow

def Payload.check (value : Payload) (ctx : ParseContext) (bodies : Bodies) (flow : Flow) : Option (List Obligation) := do
  let length ← value.infer ctx bodies flow
  if ctx.pure || flow.path.invalidReachable || !fitsLengthSummary flow.path length then none
  else some (obligations ctx bodies flow value.operand length)

def Payload.emit (value : Payload) (ctx : ParseContext) (bodies : Bodies) (state : State) : Option Sequence.Effect :=
  (value.operand.value.term.term.evaluateBytes ((TextNames.ofBindings ctx.names).byteStore state.values)
    (evaluateAt (expressionActualOps (callerAt ctx)) value.operand.value.entries bodies) state).map value.op.effect

theorem Payload.checked {value : Payload} {ctx bodies flow checks}
    (accepted : value.check ctx bodies flow = some checks) :
    ∃ length, value.infer ctx bodies flow = some length ∧ ctx.pure = false ∧
      flow.path.invalidReachable = false ∧ fitsLengthSummary flow.path length = true ∧
      checks = obligations ctx bodies flow value.operand length ∧ discharged checks = true := by
  obtain ⟨length, inferred, answer⟩ := Option.bind_eq_some_iff.mp accepted
  split at answer
  · contradiction
  · rename_i ok
    have guards : ctx.pure = false ∧ flow.path.invalidReachable = false ∧ fitsLengthSummary flow.path length = true := by
      simpa [Bool.or_eq_true, Bool.not_eq_true', not_or, and_assoc] using ok
    cases answer
    exact ⟨length, inferred, guards.1, guards.2.1, guards.2.2, rfl, obligations_discharge inferred guards.2.1 guards.2.2⟩

theorem Payload.emits {file : OriginalFile} {ctx : ParseContext} {g : Grammar file.prefixBytes IntegerOperand}
    {value : Payload} {p static reached flow state checks}
    (start : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (original : (textGrammar ctx g .string).At p value.operand) (integers : g.Original (callerAt ctx) ExpressionActual.integer)
    (names : NamesBoundsValid ctx.names) (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound ((callerAt ctx).Allows f))
    (path : flow.path.Bounded) (allowed : (callerAt ctx).Allows flow state)
    (checked : value.check ctx static flow = some checks) :
    ∃ bytes, value.emit ctx reached state = some (value.op.effect bytes) ∧
      (value.op.effect bytes).Valid ∧ value.op.effect bytes ≠ .reject := by
  obtain ⟨length, inferred, _, _, fits, _, _⟩ := value.checked checked
  obtain ⟨bytes, emitted, printable, within⟩ := text_execution start bounded original integers names same safe path allowed inferred
  obtain ⟨_, possible⟩ := allowed.2.2
  exact ⟨bytes, by simp [Payload.emit, emitted],
    value.op.effect_valid bytes (Nat.le_trans within.2.2 (fitsLengthSummary_sound possible.1 within fits)) printable,
    by cases value.op <;> simp [Op.effect]⟩

def Payload.footprint (value : Payload) (layout : FrameLayout) (prior : ExpressionFunctions.Prefix) : List ScalarProcedures.Cell :=
  Footprint.text layout prior.reads value.operand.value.term.term ++
    Footprint.collect (value.operand.value.entries.map (Footprint.arguments layout prior.reads))

def Payload.PackageShape (value : Payload) : Prop :=
  Locality.textScalar value.operand.value.term.term ∧
    ∀ entry ∈ value.operand.value.entries, ∀ arg ∈ entry.written, Locality.actualScalar arg.2.value

theorem Payload.emit_agrees (value : Payload) (ctx : ParseContext) (base : State) (layout : FrameLayout)
    {left right : SharedState} {prior : ExpressionFunctions.Prefix} {schema : StateSchema}
    (valid : prior.Valid schema) (leftFits : schema.Fits left.globals) (rightFits : schema.Fits right.globals)
    (shape : value.PackageShape) (same : SharedAgreement (value.footprint layout prior) left right) :
    value.emit ctx (prior.bodies right.globals) (Locality.state base layout right) =
      value.emit ctx (prior.bodies left.globals) (Locality.state base layout left) := by
  have outer : Locality.Included (Footprint.text layout prior.reads value.operand.value.term.term) (value.footprint layout prior) :=
    fun _ member => List.mem_append_left _ member
  have nested : Locality.Included (Footprint.collect (value.operand.value.entries.map (Footprint.arguments layout prior.reads)))
      (value.footprint layout prior) := fun _ member => List.mem_append_right _ member
  apply congrArg (Option.map value.op.effect)
  exact Locality.textBytes_agree same base layout prior.reads _ _
    (fun key included => Locality.prefix_evaluate_agrees same base layout (callerAt ctx) value.operand.value.entries
      valid leftFits rightFits shape.2 nested key included)
    ((TextNames.ofBindings ctx.names).byteStore base.values) value.operand.value.term.term shape.1 outer

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
