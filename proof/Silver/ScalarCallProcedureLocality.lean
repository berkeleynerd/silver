module

public import Silver.ScalarCallProcedureExecution
public import Silver.ScalarCallReadEffectCalls

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
open Predicate Packages Statements ExpressionFunctions

def Argument.operand : Argument → ReadExpression
  | .expression _ input => input.value
  | .inputOutput target => .atom (ExpressionActual.ofExisting (ScalarProcedures.targetRead target))

def Argument.footprint (layout : FrameLayout) (prior : Prefix) (arg : Argument) : List Cell :=
  ReadEffects.Footprint.complete layout prior.reads arg.operand.term arg.operand.nested

def Argument.PackageShape (arg : Argument) : Prop :=
  ReadEffects.Locality.actualScalar arg.operand.term ∧
    ∀ entry ∈ arg.operand.nested, ∀ value ∈ entry.written, ReadEffects.Locality.actualScalar value.2.value

theorem Argument.operand_evaluate (arg : Argument) (caller : Caller) (bodies : Bodies) (state : State) :
    arg.operand.term.evaluate (evaluateAt (expressionActualOps caller) arg.operand.nested bodies) state =
      arg.evaluate caller bodies state := by
  cases arg with
  | expression => rfl
  | inputOutput target => cases target <;> rfl

theorem Argument.evaluate_agrees {cells : List Cell} {left right : Runtime}
    {schema : StateSchema} {prior : Prefix}
    (same : Runtime.Agrees cells left right) (ctx : ParseContext) (layout : FrameLayout)
    (arg : Argument) (valid : prior.Valid schema)
    (leftFits : schema.Fits left.shared.globals) (rightFits : schema.Fits right.shared.globals)
    (shape : arg.PackageShape) (covered : ∀ cell ∈ arg.footprint layout prior, cell ∈ cells) :
    arg.evaluate (callerAt ctx) (prior.bodies right.shared.globals) (right.state layout) =
      arg.evaluate (callerAt ctx) (prior.bodies left.shared.globals) (left.state layout) := by
  have agree := ReadEffects.Locality.complete_agrees (left.state layout) layout (callerAt ctx)
    arg.operand.nested arg.operand.term valid leftFits rightFits shape.1 shape.2 (same.shared.mono covered)
  have rightView : ReadEffects.Locality.state (left.state layout) layout right.shared = right.state layout := by
    simp only [ReadEffects.Locality.state, Runtime.state, same.values, same.input, same.inputValid]
  have leftView : ReadEffects.Locality.state (left.state layout) layout left.shared = left.state layout := rfl
  rw [rightView, leftView, arg.operand_evaluate, arg.operand_evaluate] at agree
  exact agree

def Payload.reads (p : Payload) (layout : FrameLayout) (prior : Prefix) : List Cell :=
  ReadEffects.Footprint.collect (p.inputs.map (Argument.footprint layout prior))

def Payload.PackageShape (p : Payload) : Prop := ∀ arg ∈ p.inputs, arg.PackageShape

theorem Payload.inputs_agree {p : Payload} {cells : List Cell} {left right : Runtime}
    {schema : StateSchema} {prior : Prefix}
    (same : Runtime.Agrees cells left right) (ctx : ParseContext) (layout : FrameLayout)
    (valid : prior.Valid schema)
    (leftFits : schema.Fits left.shared.globals) (rightFits : schema.Fits right.shared.globals)
    (shape : p.PackageShape) (covered : ∀ cell ∈ p.reads layout prior, cell ∈ cells) :
    p.evaluateInputs (callerAt ctx) (prior.bodies right.shared.globals) (right.state layout) =
      p.evaluateInputs (callerAt ctx) (prior.bodies left.shared.globals) (left.state layout) := by
  have each (arg : Argument) (member : arg ∈ p.inputs) :
      arg.evaluate (callerAt ctx) (prior.bodies right.shared.globals) (right.state layout) =
        arg.evaluate (callerAt ctx) (prior.bodies left.shared.globals) (left.state layout) :=
    Argument.evaluate_agrees same ctx layout arg valid leftFits rightFits (shape arg member)
      (ReadEffects.Locality.Included.collect covered member)
  unfold Payload.evaluateInputs
  generalize p.inputs = inputs at each ⊢
  induction inputs with
  | nil => rfl
  | cons arg args ih =>
    simp only [Occurrence.evaluateInputs, each arg List.mem_cons_self,
      ih (fun a member => each a (List.mem_cons_of_mem _ member))]

private theorem outputs_exact {layout targets values state out}
    (ran : checkedSharedOutputs layout targets values state = some out) :
    out = copySharedOutputs layout targets values state := by
  induction targets generalizing values state out with
  | nil => cases values <;> simp_all [checkedSharedOutputs, copySharedOutputs]
  | cons target targets ih =>
    cases values with
    | nil => contradiction
    | cons value values =>
      obtain ⟨middle, written, rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp written
      cases same
      exact ih rest

/-- The same incoming inputs yield the same local results. Copyback therefore
preserves agreement on every observed package cell and on all local cells. -/
theorem Payload.local_agrees {p : Payload} {identity : Nat} {ctx : ParseContext}
    {env : Statements.Environment} {layout : FrameLayout} {cells : List Cell}
    {left right first second : Runtime} {schema : StateSchema}
    (same : Runtime.Agrees cells left right) (valid : env.functions.Valid schema)
    (leftFits : schema.Fits left.shared.globals) (rightFits : schema.Fits right.shared.globals)
    (shape : p.PackageShape) (covered : ∀ cell ∈ p.reads layout env.functions, cell ∈ cells)
    (lrun : p.runLocal identity ctx env layout left = some first)
    (rrun : p.runLocal identity ctx env layout right = some second) : first.Agrees cells second := by
  obtain ⟨inputs, evaluated, firstRest⟩ := Option.bind_eq_some_iff.mp lrun
  have inputSame := p.inputs_agree same ctx layout valid leftFits rightFits shape covered
  change (do
    let inputs ← p.evaluateInputs (callerAt ctx) (env.functions.bodies right.shared.globals) (right.state layout)
    let shared ← checkedSharedOutputs layout p.outputs (env.procedures.values identity inputs) right.shared
    pure {right with shared}) = some second at rrun
  rw [inputSame, evaluated] at rrun
  obtain ⟨a, copiedA, doneA⟩ := Option.bind_eq_some_iff.mp firstRest
  change (checkedSharedOutputs layout p.outputs (env.procedures.values identity inputs) right.shared).bind
    (fun shared => some {right with shared}) = some second at rrun
  obtain ⟨b, copiedB, doneB⟩ := Option.bind_eq_some_iff.mp rrun
  cases doneA
  cases doneB
  rw [outputs_exact copiedA, outputs_exact copiedB]
  exact ⟨copySharedOutputs_agreement same.shared layout _ _, same.values, same.input, same.inputValid, same.effects⟩

/-- The library's earlier-definition locality theorem supplies equal outputs
and agreement on its footprint. Its write theorem preserves all other observed
globals; the explicit output copies then use identical target/value pairs. -/
theorem Payload.package_agrees {p : Payload} {identity : Nat} {ctx : ParseContext}
    {env : Statements.Environment} {layout : FrameLayout} {cells : List Cell}
    {left right first second : Runtime} {schema : StateSchema} {routine : RoutineEffects}
    (same : Runtime.Agrees cells left right) (valid : env.functions.Valid schema)
    (leftFits : schema.Fits left.shared.globals) (rightFits : schema.Fits right.shared.globals)
    (shape : p.PackageShape) (covered : ∀ cell ∈ p.reads layout env.functions, cell ∈ cells)
    (library : env.library.environment.LocalOn env.library.effects)
    (known : lookupRoutine env.library.effects identity = some routine)
    (captured : routine.effects.CapturedIn cells)
    (lrun : p.runPackage identity ctx env layout left = some first)
    (rrun : p.runPackage identity ctx env layout right = some second) : first.Agrees cells second := by
  obtain ⟨inputs, evaluated, firstRest⟩ := Option.bind_eq_some_iff.mp lrun
  have inputSame := p.inputs_agree same ctx layout valid leftFits rightFits shape covered
  rw [Payload.runPackage, inputSame, evaluated] at rrun
  let a := env.library.environment.procedures identity left.shared.globals inputs
  let b := env.library.environment.procedures identity right.shared.globals inputs
  have result := library.procedures identity routine known left.shared.globals right.shared.globals inputs
    (same.shared.captures captured)
  have changedLeft := library.footprints.2 identity routine known left.shared.globals inputs
  have changedRight := library.footprints.2 identity routine known right.shared.globals inputs
  have middle : SharedAgreement cells {left.shared with globals := a.1} {right.shared with globals := b.1} :=
    ⟨EqualOn.after_call same.shared.globals result.2 changedLeft changedRight, same.shared.locals⟩
  change (checkedSharedOutputs layout p.outputs b.2 {right.shared with globals := b.1}).bind
    (fun shared => some {right with shared}) = some second at rrun
  obtain ⟨sa, copiedA, doneA⟩ := Option.bind_eq_some_iff.mp firstRest
  obtain ⟨sb, copiedB, doneB⟩ := Option.bind_eq_some_iff.mp rrun
  cases doneA
  cases doneB
  rw [outputs_exact copiedA, outputs_exact copiedB]
  have copied := copySharedOutputs_agreement middle layout p.outputs a.2
  have values : b.2 = a.2 := result.1
  rw [values]
  exact ⟨copied, same.values, same.input, same.inputValid, same.effects⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
