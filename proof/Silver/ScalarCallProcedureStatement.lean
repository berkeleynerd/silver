module

public import Silver.ScalarProcedureCallNativeOriginal
public import Silver.ScalarCallLoopExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
open Predicate Packages Statements ExpressionFunctions ProcedureCallNative

/-- A resolved call retains the exact formal-order payload and, for a library
procedure, the source declaration's effect summary. The runtime frame is passed
by the containing body, rather than stored as a second caller frame. -/
inductive Statement
  | localCall (identity : Nat) (payload : Payload)
  | libraryCall (identity : Nat) (payload : Payload) (routine : RoutineEffects)

def Statement.payload : Statement → Payload
  | .localCall _ p | .libraryCall _ p _ => p

def Statement.after (call : Statement) (ctx : ParseContext) (layout : FrameLayout) (flow : Flow) : Flow :=
  match call with
  | .localCall _ p => p.afterCall (p.afterLocal flow)
  | .libraryCall _ p routine => p.afterCall (p.afterPackage ctx layout routine.effects.writes flow)

def Statement.run (call : Statement) (ctx : ParseContext) (env : Statements.Environment)
    (layout : FrameLayout) (state : Runtime) : Option Runtime :=
  match call with
  | .localCall identity p => p.runLocal identity ctx env layout state
  | .libraryCall identity p _ => p.runPackage identity ctx env layout state

/-- This joins the resolved source declaration to the earlier runtime prefix.
It is established by declaration-prefix construction, not by executing a call. -/
def Statement.Matches (call : Statement) (env : Statements.Environment) : Prop :=
  match call with
  | .localCall identity p => p.LocalMatch env.procedures identity
  | .libraryCall identity p routine =>
    lookupRoutine env.library.environment.signatures identity = some (.procedure p.signature) ∧
      lookupRoutine env.library.effects identity = some routine ∧ p.PackageMatch env.library identity routine

structure Callable (env : Statements.Environment) (schema : StateSchema) : Prop where
  locals : env.procedures.Valid
  library : env.library.environment.Typed schema
  effects : env.library.environment.RespectsEffects env.library.effects
  packageProcedures : env.library.ValidProcedures schema

def originalStatement (site : ProcedureCallNative.Site) (p : Payload) : Identity → Statement
  | .localProcedure identity => .localCall identity p
  | .libraryProcedure identity => .libraryCall identity p
      ⟨(site.catalog.library.routineAt identity).signature site.catalog.library,
        (site.catalog.library.routineAt identity).effects site.catalog.library⟩

theorem originalStatement_payload (site : ProcedureCallNative.Site) (p : Payload) (id : Identity) :
    (originalStatement site p id).payload = p := by cases id <;> rfl

theorem originalStatement_flow (site : ProcedureCallNative.Site) (p : Payload) (id : Identity)
    (layout : FrameLayout) :
    (originalStatement site p id).after site.ctx layout (site.ctx.flow site.before.scan.facts) =
      ProcedureCallNative.outFlow site layout p id := by cases id <;> rfl

/-- All operands and their checks come from the original semicolon-terminated
native call. Alias separation and the original mask trace remain in `facts`. -/
theorem Original.statement_checked {file} {s : Sources file} {site id p out}
    (original : Original s site id p out) (context : Context s site)
    {layout} (caller : CallerFrame site layout) {prior : Prefix}
    (stored : prior.StoredReads site.catalog.library) :
    let call := originalStatement site p id
    call.payload.check (callerAt site.ctx) (s.bodies site.catalog) (site.ctx.flow site.before.scan.facts) =
      some (call.payload.obligations (callerAt site.ctx) (s.bodies site.catalog) (site.ctx.flow site.before.scan.facts)) ∧
    discharged (call.payload.obligations (callerAt site.ctx) (s.bodies site.catalog)
      (site.ctx.flow site.before.scan.facts)) = true ∧
    site.ctx.flow out.scan.facts = call.after site.ctx layout (site.ctx.flow site.before.scan.facts) := by
  have facts := original.facts context caller stored
  dsimp only
  rw [originalStatement_payload, originalStatement_flow]
  exact ⟨facts.checked, facts.discharged, facts.flow⟩

theorem Statement.executed {call : Statement} {file : OriginalFile} {ctx : ParseContext}
    {env : Statements.Environment} {layout : FrameLayout} {schema : StateSchema}
    {reference : Frame} {flow : Flow} {checks : List Obligation}
    (original : OriginalArguments file (callerAt ctx) call.payload.inputs)
    (checked : call.payload.check (callerAt ctx) (env.functions.bodies reference) flow = some checks)
    (functions : env.functions.Valid schema) (callable : Callable env schema)
    (matched : call.Matches env) (valid : schema.Valid) (frame : layout.Context schema ctx.analysis)
    (bounded : flow.path.Bounded)
    {state : Runtime} (fits : state.Fits ctx layout schema flow) :
    ∃ out, call.run ctx env layout state = some out ∧
      out.Fits ctx layout schema (call.after ctx layout flow) ∧
      ProcedureEffects.Extension state.inputValid (call.payload.summary.outputAt flow.path) state.effects out.effects := by
  cases call with
  | localCall identity p =>
    obtain ⟨out, ran, fit, effects, _⟩ := p.local_execution original checked functions callable.locals matched valid frame bounded fits
    exact ⟨out, ran, fit, effects⟩
  | libraryCall identity p routine =>
    obtain ⟨out, ran, fit, effects, _⟩ := p.package_execution original checked functions callable.packageProcedures
      matched.2.2 valid frame bounded fits
    exact ⟨out, ran, fit, effects⟩

private theorem checked_outputs_exact {layout targets values state out}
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

private theorem outputs_readonly {layout : FrameLayout} {analysis : Integer.Analysis}
    {bits : Boolean.Analysis} {targets domains values state out}
    (unique : layout.Injective) (checked : ScalarProcedures.checkTargets analysis bits domains targets = true)
    (ran : checkedSharedOutputs layout targets values state = some out)
    {index} (fixed : analysis.mutable index = false) :
    (out.view layout).integers index = (state.view layout).integers index := by
  rw [checked_outputs_exact ran]
  have same := ScalarProcedures.copyBack_integer_unchanged
    (state := scalarState (state.view layout)) (values := values) checked fixed
  rw [← scalarState_copySharedOutputs unique] at same
  exact same

/-- Procedure copyback preserves enclosing binders. Hidden library writes also
preserve them: the source-derived frame maps every readonly scalar to local
storage. No callee execution or fitting-result assumption is needed here. -/
theorem Statement.progress {call : Statement} {ctx : ParseContext} {env : Statements.Environment}
    {layout : FrameLayout} {schema : StateSchema} {static : Bodies} {flow checks}
    (checked : call.payload.check (callerAt ctx) static flow = some checks)
    (frame : layout.Context schema ctx.analysis) {state out : Runtime}
    (ran : call.run ctx env layout state = some out) : Loops.Progress ctx.analysis layout state out := by
  have targets := (Payload.checked checked).2.1
  cases call with
  | localCall identity p =>
    obtain ⟨inputs, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨returned, _, copy⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨shared, copied, done⟩ := Option.bind_eq_some_iff.mp copy
    cases done
    exact Loops.Progress.ofAppend rfl rfl ⟨returned.events, rfl⟩
      (fun _ fixed => outputs_readonly frame.unique targets copied fixed)
  | libraryCall identity p routine =>
    obtain ⟨inputs, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨entry, _, invoke⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨globals, returned⟩, _, copy⟩ := Option.bind_eq_some_iff.mp invoke
    obtain ⟨shared, copied, done⟩ := Option.bind_eq_some_iff.mp copy
    cases done
    refine Loops.Progress.ofAppend rfl rfl ⟨returned.events, rfl⟩ ?_
    intro index fixed
    exact (outputs_readonly frame.unique targets copied fixed).trans
      (replaceGlobals_readonly frame state.shared _ fixed)

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
