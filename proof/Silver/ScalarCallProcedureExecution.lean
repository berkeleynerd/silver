module

public import Silver.ScalarCallProcedurePayload
public import Silver.ScalarCallStatementRuntime

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
open Predicate Packages Statements

def Payload.afterLocal (p : Payload) (flow : Flow) : Flow :=
  ScalarProcedures.afterTargets p.outputTypes p.outputs flow

def Payload.allWrites (p : Payload) (layout : FrameLayout) (hidden : List Cell) : List Cell :=
  hidden ++ globalCells layout (p.outputs.map ScalarProcedures.targetCell)

/-- Explicit formal domains are installed before visible written globals are
reset. This is the order in the native call's final scan. -/
def Payload.afterPackage (p : Payload) (ctx : ParseContext) (layout : FrameLayout)
    (hidden : List Cell) (flow : Flow) : Flow :=
  resetGlobalFlow ctx.analysis.declared layout (p.allWrites layout hidden) (p.afterLocal flow)

def Payload.runLocal (p : Payload) (identity : Nat) (ctx : ParseContext)
    (env : Statements.Environment) (layout : FrameLayout) (s : Runtime) : Option Runtime := do
  let inputs ← p.evaluateInputs (callerAt ctx) (env.functions.bodies s.shared.globals) (s.state layout)
  let shared ← checkedSharedOutputs layout p.outputs (env.procedures.values identity inputs) s.shared
  return {s with shared}

def Payload.runPackage (p : Payload) (identity : Nat) (ctx : ParseContext)
    (env : Statements.Environment) (layout : FrameLayout) (s : Runtime) : Option Runtime := do
  let inputs ← p.evaluateInputs (callerAt ctx) (env.functions.bodies s.shared.globals) (s.state layout)
  let result := env.library.environment.procedures identity s.shared.globals inputs
  let shared ← checkedSharedOutputs layout p.outputs result.2 {s.shared with globals := result.1}
  return {s with shared}

/-- Earlier local definitions supply their proved result domains. The mixed
actuals run once in the original state and copyback checks every declared
output conversion. No string, argument or observable-effect state is lost. -/
theorem Payload.local_execution {p : Payload} {identity : Nat} {file : OriginalFile}
    {ctx : ParseContext} {env : Statements.Environment} {layout : FrameLayout}
    {schema : StateSchema} {reference : Frame} {flow : Flow} {checks : List Obligation}
    (original : OriginalArguments file (callerAt ctx) p.inputs)
    (checked : p.check (callerAt ctx) (env.functions.bodies reference) flow = some checks)
    (functions : env.functions.Valid schema) (procedures : env.procedures.Valid)
    (found : ScalarProcedures.lookup env.procedures.signatures identity = some p.signature)
    (valid : schema.Valid) (frame : layout.Context schema ctx.analysis)
    {s : Runtime} (fits : s.Fits ctx layout schema flow) :
    ∃ out, p.runLocal identity ctx env layout s = some out ∧
      out.Fits ctx layout schema (p.afterLocal flow) ∧
      out.effects = s.effects ∧
      ChangesOnly (globalCells layout (p.outputs.map ScalarProcedures.targetCell)) s.shared.globals out.shared.globals := by
  have permission : (callerAt ctx).Allows flow (s.state layout) :=
    ⟨trivial, fits.strings, s.effects.contains .reject, fits.allowed⟩
  obtain ⟨inputs, evaluated, returned⟩ := p.local_results procedures found original checked
    (env.functions.bodies_declarations reference s.shared.globals)
    (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready functions).sound fits.globals hit _) permission
  let values := env.procedures.values identity inputs
  let next := copySharedOutputs layout p.outputs values s.shared
  have targets := (Payload.checked checked).2.1
  have copied := sharedOutputs_fits frame valid fits.globals fits.declared fits.allowed.2 targets returned
  refine ⟨{s with shared := next}, ?_, ?_, rfl, copySharedOutputs_changes layout p.outputs values s.shared⟩
  · rw [Payload.runLocal, evaluated]
    change (checkedSharedOutputs layout p.outputs values s.shared).bind
      (fun shared => some {s with shared}) = _
    rw [checkedSharedOutputs_agrees targets returned]
    rfl
  · exact ⟨copied.1, copied.2.1, fits.strings,
      ⟨by simpa only [Payload.afterLocal, ScalarProcedures.afterTargets_path] using fits.allowed.1, copied.2.2⟩,
      fits.effects⟩

/-- The package body may update its declared hidden footprint, then explicit
outputs are copied back. Main's argument/rejection context is preserved, and
the resulting flow forgets precisely the possibly written visible globals. -/
theorem Payload.package_execution {p : Payload} {identity : Nat} {file : OriginalFile}
    {ctx : ParseContext} {env : Statements.Environment} {layout : FrameLayout}
    {schema : StateSchema} {reference : Frame} {flow : Flow} {checks : List Obligation} {routine : RoutineEffects}
    (original : OriginalArguments file (callerAt ctx) p.inputs)
    (checked : p.check (callerAt ctx) (env.functions.bodies reference) flow = some checks)
    (functions : env.functions.Valid schema) (procedures : env.library.environment.Typed schema)
    (effects : env.library.environment.RespectsEffects env.library.effects)
    (found : lookupRoutine env.library.environment.signatures identity = some (.procedure p.signature))
    (known : lookupRoutine env.library.effects identity = some routine)
    (valid : schema.Valid) (frame : layout.Context schema ctx.analysis)
    {s : Runtime} (fits : s.Fits ctx layout schema flow) :
    ∃ out, p.runPackage identity ctx env layout s = some out ∧
      out.Fits ctx layout schema (p.afterPackage ctx layout routine.effects.writes flow) ∧
      out.effects = s.effects ∧
      ChangesOnly (p.allWrites layout routine.effects.writes) s.shared.globals out.shared.globals := by
  have permission : (callerAt ctx).Allows flow (s.state layout) :=
    ⟨trivial, fits.strings, s.effects.contains .reject, fits.allowed⟩
  obtain ⟨inputs, evaluated, returnedFit, valuesFit⟩ := p.package_results procedures fits.globals found original checked
    (env.functions.bodies_declarations reference s.shared.globals)
    (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready functions).sound fits.globals hit _) permission
  let result := env.library.environment.procedures identity s.shared.globals inputs
  let middle : SharedState := {s.shared with globals := result.1}
  let final := copySharedOutputs layout p.outputs result.2 middle
  let writes := p.allWrites layout routine.effects.writes
  have changes : ChangesOnly routine.effects.writes s.shared.globals result.1 :=
    effects.2 identity routine known s.shared.globals inputs
  have reset := resetGlobalFlow_allows frame.covered fits.allowed returnedFit changes
  have full := replaceGlobals_declared_fits frame.covered fits.declared returnedFit
  have targets := (Payload.checked checked).2.1
  have copied := sharedOutputs_fits
    (flow := resetGlobalFlow ctx.analysis.declared layout routine.effects.writes flow)
    frame valid returnedFit full reset.2 targets valuesFit
  have outputFlow : (p.afterLocal (resetGlobalFlow ctx.analysis.declared layout routine.effects.writes flow)).Allows
      s.inputValid s.input.length (s.effects.contains .reject) (final.view layout).integers :=
    ⟨by simpa only [Payload.afterLocal, ScalarProcedures.afterTargets_path, resetGlobalFlow] using fits.allowed.1,
      copied.2.2⟩
  have finalFlow := resetGlobalFlow_allows frame.covered outputFlow copied.1 (changesOnly_refl writes final.globals)
  have order := resetGlobalFlow_afterTargets (layout := layout) (declared := ctx.analysis.declared)
    (writes := routine.effects.writes) (allWrites := writes) (fun _ hit => List.mem_append_left _ hit)
    p.outputs p.outputTypes flow
  change (resetGlobalFlow ctx.analysis.declared layout writes
    (ScalarProcedures.afterTargets p.outputTypes p.outputs
      (resetGlobalFlow ctx.analysis.declared layout routine.effects.writes flow))).Allows _ _ _ _ at finalFlow
  rw [order] at finalFlow
  refine ⟨{s with shared := final}, ?_, ?_, rfl, ?_⟩
  · rw [Payload.runPackage, evaluated]
    change (checkedSharedOutputs layout p.outputs result.2 middle).bind
      (fun shared => some {s with shared}) = _
    rw [checkedSharedOutputs_agrees targets valuesFit]
    rfl
  · exact ⟨copied.1, copied.2.1, fits.strings, finalFlow, fits.effects⟩
  · exact changesOnly_sequence changes (copySharedOutputs_changes layout p.outputs result.2 middle)

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
