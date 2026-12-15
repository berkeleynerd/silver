module

public import Silver.ProtectedApplicationProcedureExecution
public import Silver.ProtectedApplicationBasicFlow

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarFunctions
open ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ProcedureCallNative ControlNative

/-- An acquiring procedure arm retains the actual head, traversal and
semicolon, together with the reached declaration and caller frame. -/
structure ProcedureReading {file : OriginalFile} (site : BasicStatement.Site file)
    (layout : FrameLayout) (id : Identity) (after : Nat)
    (trace : CallTrace site.sources ⟨site.procedure, id, after⟩ (procedureBody site id after)) : Prop where
  context : Context site.sources site.procedure
  caller : CallerFrame site.procedure layout
  enabled : (frame site).enabled = true
  assignment : (frame site).rhs = 0
  acquired : acquiring site.catalog id = true

noncomputable def procedureStatement {file} (site : BasicStatement.Site file) (id : Identity) (after : Nat)
    (trace : CallTrace site.sources ⟨site.procedure, id, after⟩ (procedureBody site id after)) :
    ProcedureCall.Statement :=
  ProcedureCall.originalStatement site.procedure
    ((Invocation.mk site.procedure id after).payload site.sources trace.parsed.rows) id

noncomputable def procedureResult {file} (site : BasicStatement.Site file) (id : Identity) (after : Nat) :
    ApplicationScan := called (originalCalls site) (frame site) id after

attribute [local irreducible] ProcedureCallNative.run ProcedureCallNative.originalRead originalCalls

/-- Checking and copyback flow are derived from the common native trace;
the protected wrapper's acquisition write does not replace any call field. -/
theorem ProcedureReading.facts {file site layout id after trace}
    (read : ProcedureReading (file := file) site layout id after trace) :
    let call := procedureStatement site id after trace
    ProcedureCall.OriginalArguments file (callerAt site.ctx.model) call.payload.inputs ∧
      call.payload.check (callerAt site.ctx.model) (site.sources.bodies site.catalog)
        (site.ctx.model.flow site.before.scan.facts) =
          some (call.payload.obligations (callerAt site.ctx.model) (site.sources.bodies site.catalog)
            (site.ctx.model.flow site.before.scan.facts)) ∧
      discharged (call.payload.obligations (callerAt site.ctx.model) (site.sources.bodies site.catalog)
        (site.ctx.model.flow site.before.scan.facts)) = true ∧
      site.ctx.model.flow (procedureResult site id after).scan.facts =
        call.after site.ctx.model layout (site.ctx.model.flow site.before.scan.facts) := by
  obtain ⟨_, arguments, checked⟩ := checked_payload site.sources read.context trace.headStart trace.headBound trace.call
  dsimp only [procedureStatement]
  rw [ProcedureCall.originalStatement_payload]
  refine ⟨arguments, checked, ProcedureCall.Payload.discharged checked, ?_⟩
  change site.ctx.model.flow (procedureResult site id after).scan.facts =
    (ProcedureCall.originalStatement site.procedure
      ((Invocation.mk site.procedure id after).payload site.sources trace.parsed.rows) id).after
        site.procedure.ctx layout (site.procedure.ctx.flow site.procedure.before.scan.facts)
  rw [ProcedureCall.originalStatement_flow]
  exact trace.flow read.context read.caller

theorem ProcedureReading.flow_at {file site physical id after trace}
    (read : ProcedureReading (file := file) site physical id after trace) {layout : FrameLayout}
    (addresses : physical.GlobalAgreement layout) :
    site.ctx.model.flow (procedureResult site id after).scan.facts =
      (procedureStatement site id after trace).after site.ctx.model layout
        (site.ctx.model.flow site.before.scan.facts) := by
  change site.ctx.model.flow (procedureResult site id after).scan.facts =
    (ProcedureCall.originalStatement site.procedure
      ((Invocation.mk site.procedure id after).payload site.sources trace.parsed.rows) id).after
        site.procedure.ctx layout (site.procedure.ctx.flow site.procedure.before.scan.facts)
  rw [ProcedureCall.originalStatement_flow]
  exact (trace.flow read.context read.caller).trans (ProcedureCall.outFlow_agrees addresses ..)

theorem ProcedureReading.runtimeFields {file site layout id after trace}
    (_read : ProcedureReading (file := file) site layout id after trace) :
    effectFields (procedureResult site id after) =
      (effectFields site.before).afterCall site.before.scan.facts.path
        (procedureStatement site id after trace).payload.effects := by
  rw [procedureStatement, ProcedureCall.originalStatement_payload]
  rw [show effectFields (procedureResult site id after) =
    effectFields (run ⟨site.procedure, id, after⟩ (originalRead site.sources)) from by
      unfold procedureResult called originalCalls
      rfl]
  exact trace.call.transfer.1

theorem ProcedureReading.outputOnInvalid {file site layout id after trace}
    (read : ProcedureReading (file := file) site layout id after trace) :
    (procedureResult site id after).scan.outputOnInvalid =
      (site.before.scan.outputOnInvalid ||
        (procedureStatement site id after trace).payload.summary.outputAt site.before.scan.facts.path) :=
  congrArg EffectFields.outputOnInvalid read.runtimeFields

theorem ProcedureReading.selected {file site layout id after trace}
    (_read : ProcedureReading (file := file) site layout id after trace) :
    (ProcedureTables.mk site.locals site.catalog.library site.ctx.model.arrayTypes site.catalog.role).selected
      (procedureStatement site id after trace) :=
  procedure_selected site id after trace.parsed.rows trace.originBound trace.header

/-- The call executes on an arbitrary fitting runtime, retaining its input
world and the effect extension dictated by the selected source declaration. -/
theorem ProcedureReading.executed {file site physical id after trace}
    (read : ProcedureReading (file := file) site physical id after trace) {layout : FrameLayout}
    (addresses : physical.GlobalAgreement layout)
    {env : Statements.Environment} {reference : ScalarFunctions.Frame} {schema : StateSchema}
    (same : site.sources.bodies site.catalog = env.functions.bodies reference)
    (matched : (procedureStatement site id after trace).Matches env)
    (functions : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema)
    (valid : schema.Valid) (frame : layout.Context schema site.ctx.model.analysis)
    {state : Statements.Runtime}
    (fits : state.Fits site.ctx.model layout schema (site.ctx.model.flow site.before.scan.facts)) :
    ∃ out, (procedureStatement site id after trace).run site.ctx.model env layout state = some out ∧
      out.Fits site.ctx.model layout schema (site.ctx.model.flow (procedureResult site id after).scan.facts) ∧
      Loops.Progress site.ctx.model.analysis layout state out (procedureResult site id after).scan.outputOnInvalid := by
  obtain ⟨arguments, checked, _, _⟩ := read.facts
  rw [same] at checked
  obtain ⟨out, ran, fit, effect⟩ := ProcedureCall.Statement.executed arguments checked functions callable
    matched valid frame read.context.within fits
  have raw := ProcedureCall.Statement.progress checked frame ran
  have extension := effect.weaken fun quiet =>
    (Bool.or_eq_false_iff.mp (read.outputOnInvalid.symm.trans quiet)).2
  exact ⟨out, ran, (read.flow_at addresses).symm ▸ fit, ⟨raw.input, raw.inputValid, extension, raw.readonly⟩⟩

end Silver.Packages.ProtectedObjects.ApplicationBasic
