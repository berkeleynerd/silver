module

public import Silver.ProtectedActionHistory
public import Silver.ScalarCallProcedureExecution

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open ScalarFunctions
open ScalarProcedures (World Return)
open ScalarFunctions.Occurrence (callerAt)
open ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)

/-- Ordinary package routines are completed after the protected body. They
may introduce more callable slots in the same table. -/
def installLater (schema : StateSchema) (library : RoutineLibrary) : List Body → RoutineLibrary
  | [] => library
  | body :: remaining => installLater schema (body.extend schema library) remaining

theorem installLater_keeps (schema : StateSchema) (library : RoutineLibrary) (later : List Body)
    {identity : Nat} (prior : identity ≤ library.environment.signatures.length) :
    (installLater schema library later).procedureAt identity = library.procedureAt identity ∧
    (installLater schema library later).environment.functions identity = library.environment.functions identity := by
  induction later generalizing library with
  | nil => exact ⟨rfl, rfl⟩
  | cons body more ih =>
    have still : identity ≤ (body.extend schema library).environment.signatures.length := by
      simpa only [Body.extend, List.length_append, List.length_cons, List.length_nil] using Nat.le_succ_of_le prior
    have remaining := ih _ still
    exact ⟨remaining.1.trans (body.extend_keeps_entry schema library prior),
      remaining.2.trans (body.extend_previous schema library prior).1⟩

theorem procedure_slot {body : Body} {signature} (kind : body.signature = .procedure signature)
    (schema : StateSchema) (library : RoutineLibrary) (later : List Body) :
    let id := library.environment.signatures.length + 1
    (installLater schema (body.extend schema library) later).procedureAt id =
      some ⟨signature, body.effects, body.summary, body.dispatch schema⟩ := by
  dsimp only
  have endSlot : library.environment.signatures.length + 1 ≤
      (body.extend schema library).environment.signatures.length := by simp [Body.extend]
  rw [(installLater_keeps schema _ later endSlot).1, body.extend_entry]
  simp only [Body.procedureEntry, kind]

/-- The package getter dispatch must return the value computed by this actual
body from the store at *this* invocation. It preserves that store through the
next action and derives the full declared result range even for unused rows. -/
theorem getter_snapshot {body : Body} {signature} (kind : body.signature = .function signature)
    {schema : StateSchema} (valid : schema.Valid) (checked : CheckedAction schema body)
    (library : RoutineLibrary) (later : List Body) (frame : Frame) (fits : schema.Fits frame)
    (args : List Value) (typed : ArgumentsFit body.signature.inputTypes args) :
    let id := library.environment.signatures.length + 1
    let value := (installLater schema (body.extend schema library) later).environment.functions id frame args
    signature.result.Contains value ∧ body.run .static frame args = some (frame, ⟨[value], []⟩) := by
  dsimp only
  have endSlot : library.environment.signatures.length + 1 ≤
      (body.extend schema library).environment.signatures.length := by simp [Body.extend]
  rw [(installLater_keeps schema _ later endSlot).2]
  have reached := body.total_reached valid checked.covered checked.sound checked.writes checked.locality
    World.static_fits fits typed
  obtain ⟨out, result, equal⟩ : ∃ out result, body.total schema .static frame args = (out, result) := by
    exact ⟨_, _, rfl⟩
  rw [equal] at reached
  obtain ⟨ran, _, results, _, _⟩ := reached
  have frameEq := changesOnly_empty (checked.readOnly signature kind ▸ checked.writes _ _ _ _ _ ran)
  have silent := checked.quiet _ _ _ _ _ ran
  cases result with
  | mk outputs events =>
    change events = [] at silent
    subst events
    change ArgumentsFit body.signature.outputTypes outputs at results
    rw [kind] at results
    cases outputs with
    | nil => contradiction
    | cons value rest =>
      obtain ⟨contained, empty⟩ := results
      cases rest with
      | nil =>
        subst out
        simpa only [Body.extend, ↓reduceIte, kind, equal, List.headD_cons] using And.intro contained ran
      | cons => contradiction

/-- Formal-order actual evaluation, the original procedure invocation, and
checked copy-back are separate executable steps of the existing package call.
This equality keeps the caller's text, argument world and ordered I/O trace. -/
theorem procedure_call_copyback {ctx : Predicate.ParseContext} {env : Statements.Environment}
    {layout : FrameLayout} {caller : Statements.Runtime} {identity : Nat}
    {body : Body} {sig : ScalarProcedures.Signature} {schema : StateSchema}
    (kind : body.signature = .procedure sig) (valid : schema.Valid) (checked : CheckedAction schema body)
    (operand : ProcedureCall.Payload) (signature : operand.signature = sig)
    (slot : env.library.procedureAt identity = some ⟨sig, body.effects, body.summary, body.dispatch schema⟩)
    {args : List Value}
    (evaluated : operand.evaluateInputs (callerAt ctx) (env.functions.bodies caller.shared.globals)
      (caller.state layout) = some args)
    (typed : ArgumentsFit operand.inputTypes args) (world : caller.world.Fits)
    (fits : schema.Fits caller.shared.globals) {analysis booleans}
    (targets : ScalarProcedures.checkTargets analysis booleans operand.outputTypes operand.outputs = true) :
    ∃ out result, body.run caller.world caller.shared.globals args = some (out, result) ∧
      schema.Fits out ∧ ArgumentsFit operand.outputTypes result.outputs ∧
      result.events = [] ∧
      operand.runPackage identity ctx env layout caller = some {caller with
        shared := copySharedOutputs layout operand.outputs result.outputs {caller.shared with globals := out}} := by
  have argsFit : ArgumentsFit body.signature.inputTypes args := by
    simpa only [kind, RoutineSignature.inputTypes, ProcedureCall.Payload.inputTypes, signature] using typed
  obtain ⟨out, result, dispatch, ran, fit, returned⟩ :=
    body.dispatch_reached valid checked.covered checked.sound checked.writes checked.locality world fits argsFit
  have outputFit : ArgumentsFit operand.outputTypes result.outputs := by
    simpa only [kind, RoutineSignature.outputTypes, ProcedureCall.Payload.outputTypes, signature] using returned.1
  have silent := checked.quiet _ _ _ _ _ ran
  refine ⟨out, result, ran, fit, outputFit, silent, ?_⟩
  simp only [ProcedureCall.Payload.runPackage, Option.bind_eq_bind, evaluated, slot, dispatch,
    Option.bind_some, checkedSharedOutputs_agrees targets outputFit, Statements.Runtime.finishProcedure,
    silent, List.append_nil]
  rfl

end Silver.Packages.ProtectedObjects
