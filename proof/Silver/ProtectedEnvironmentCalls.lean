module

public import Silver.ProtectedActionHistory
public import Silver.ProtectedEdgeCoverage
public import Silver.ProtectedControlComposition

@[expose] public section

namespace Silver.Packages.ProtectedObjects.EnvironmentTrace
open Predicate PackageBindings ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ExpressionFunctions Statements

/-- An immediate call of the current routine. The observation of a procedure
precedes copy-back. A getter has its own incoming store and returned scalar,
including when used by an ordinary output initializer. -/
inductive Visit
  | getter (id : Nat) (before : Frame) (args : List Value) (value : Value)
  | procedure (id : Nat) (before : Frame) (args : List Value) (world : ScalarProcedures.World)
      (observed : Observation)

def Visit.id : Visit → Nat
  | .getter n .. | .procedure n .. => n

/-- Recover the exact argument vector used at the root of the occurrence
evaluator. In particular a second getter cannot reuse an earlier value or
arbitrarily pick a different tuple in the same declared domains. -/
def Evaluated (ops : Operations ExpressionActual) (entries : List (Entry ExpressionActual))
    (bodies : Bodies) (state : State) (key : Key) (args : List Value) (value : Value) : Prop :=
  ∃ selected, resolve entries bodies key = some selected ∧
    evaluateInputs (fun arg => ops.evaluate
      (withinActual key arg.2 (evaluate ops entries bodies key.site.width))
      state arg.2.value) selected.arguments = some args ∧
    ArgumentsFit selected.body.signature.formals args ∧
    selected.body.execute state args = some value

theorem evaluated {ops : Operations ExpressionActual} {entries bodies state key value}
    (ran : evaluateAt ops entries bodies state key = some value) :
    ∃ args, Evaluated ops entries bodies state key args value := by
  rw [evaluateAt, evaluate] at ran
  obtain ⟨selected, found, inputs⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨args, actuals, invoked⟩ := Option.bind_eq_some_iff.mp inputs
  split at invoked
  · rename_i checked
    obtain ⟨v, executed, result⟩ := Option.bind_eq_some_iff.mp invoked
    split at result
    · cases result
      exact ⟨_, _, found, actuals, (checkArguments_iff _ _).mp checked, executed⟩
    · contradiction
  · contradiction

/-- The exact scalar prefix and successful evaluated root establish the
function slot, its input types and its result at this store. -/
theorem Evaluated.getter {ops entries state key args value} {p : Prefix} {before : Frame} {id : Nat}
    (ran : Evaluated ops entries (p.bodies before) state key args value)
    (callee : key.callee = .packageFunction id) (positive : 0 < id) :
    ∃ f, p.routines[id - 1]? = some (some f) ∧ ArgumentsFit f.signature.formals args ∧
      f.run before args = some value := by
  obtain ⟨selected, found, _, fit, executed⟩ := ran
  obtain ⟨_, _, slot, _⟩ := resolve_source found
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [callee, Prefix.bodies] at slot
  obtain ⟨f, present, same⟩ := Option.map_eq_some_iff.mp slot
  rw [← same] at fit executed
  refine ⟨f, ?_, fit, executed⟩
  cases h : p.routines[k]? with
  | none => rw [h] at present; contradiction
  | some item =>
    rw [h] at present
    change item = some f at present
    exact h.trans (congrArg some present)

/-- A source getter is always a singleton operation. The selected key is
present in the syntax even when this occurrence is not reached. -/
theorem getter_edge {file ctx catalog g position kind call}
    (source : Getter.At file ctx catalog g position kind call) (typed : catalog.library.Typed)
    {info caller} (edges : Locking.ExpressionEdges info caller (call.materialize file position kind)) :
    ∃ id, (call.entry file position kind ReadExpression.term).key.callee = .packageFunction id ∧
      Locking.Direct info caller id ∧ 0 < id ∧ id ≤ catalog.library.protectedRoutineCount := by
  obtain ⟨id, callee, selected⟩ := source.header.selected
  have bounds := selected.slot
  have capacity : catalog.library.completed ≤ maxRoutines := typed.2.2.2.2.2.2.1
  have member : (call.entry file position kind ReadExpression.term).key ∈
      (call.materialize file position kind).term.calls := by
    cases kind <;> exact List.mem_cons_self
  exact ⟨id, callee, edges _ member id callee bounds.1 (Nat.le_trans bounds.2.1 capacity), bounds.1, bounds.2.2.1⟩

/-- The adapter must run once even for a procedure with zero outputs. A
local procedure can only use its local table. It contributes no package call. -/
inductive ProcedureAt (ctx : ParseContext) (env : Statements.Environment) (layout : FrameLayout)
    (schema : StateSchema) (s : Runtime) : ProcedureCall.Statement → Runtime → List Visit → Prop
  | localCall {id out} {p : ProcedureCall.Payload} (ran : p.runLocal id ctx env layout s = some out) :
      ProcedureAt ctx env layout schema s (.localCall id p) out []
  | libraryCall {id routine inputs globals shared} {p : ProcedureCall.Payload} {entry : ProcedureEntry} {result : ScalarProcedures.Return}
      (evaluated : p.evaluateInputs (callerAt ctx) (env.functions.bodies s.shared.globals) (s.state layout) = some inputs)
      (found : env.library.procedureAt id = some entry)
      (fits : schema.Fits s.shared.globals) (permitted : s.world.Fits)
      (typed : ArgumentsFit (ScalarProcedures.inputTypes entry.signature.formals) inputs)
      (invoked : entry.run s.world s.shared.globals inputs = some (globals, result))
      (copied : checkedSharedOutputs layout p.outputs result.outputs {s.shared with globals} = some shared) :
      ProcedureAt ctx env layout schema s (.libraryCall id p routine) (s.finishProcedure shared result)
        [.procedure id s.shared.globals inputs s.world ⟨globals, result⟩]

theorem procedure_at {call : ProcedureCall.Statement} {file : OriginalFile} {ctx : ParseContext}
    {env : Statements.Environment} {layout : FrameLayout} {schema : StateSchema}
    {reference : Frame} {flow : Flow} {checks : List Obligation}
    (original : ProcedureCall.OriginalArguments file (callerAt ctx) call.payload.inputs)
    (checked : call.payload.check (callerAt ctx) (env.functions.bodies reference) flow = some checks)
    (functions : env.functions.Valid schema) (matched : call.Matches env) (bounded : flow.path.Bounded)
    {s out : Runtime} (fits : s.Fits ctx layout schema flow)
    (ran : call.run ctx env layout s = some out) :
    ∃ visits, ProcedureAt ctx env layout schema s call out visits := by
  cases call with
  | localCall id p => exact ⟨[], .localCall ran⟩
  | libraryCall id p routine =>
    have permission : (callerAt ctx).Allows flow (s.state layout) :=
      ⟨trivial, fits.strings, s.effects.contains .reject, fits.allowed⟩
    obtain ⟨inputs, evaluated, args⟩ := p.inputs_evaluated original checked
      (env.functions.bodies_declarations reference s.shared.globals)
      (fun _ _ hit _ => (Prefix.ready functions).sound fits.globals hit _) permission
    obtain ⟨entry, found, signature, _⟩ := matched.2.2
    obtain ⟨_, actual, rest⟩ := Option.bind_eq_some_iff.mp ran
    cases Option.some.inj (actual.symm.trans evaluated)
    obtain ⟨_, lookup, invocation⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj (lookup.symm.trans found)
    obtain ⟨⟨globals, result⟩, invoked, remaining⟩ := Option.bind_eq_some_iff.mp invocation
    obtain ⟨shared, copied, done⟩ := Option.bind_eq_some_iff.mp remaining
    cases done
    exact ⟨_, .libraryCall evaluated found fits.globals (fits.world bounded) (signature.symm ▸ args) invoked copied⟩

end Silver.Packages.ProtectedObjects.EnvironmentTrace
