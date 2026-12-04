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

def Payload.afterCall (p : Payload) (flow : Flow) : Flow :=
  {flow with path := p.summary.afterCall flow.path}

/-- Matching identifies the actual completed slot and the scanner summary
selected by the source call, including slots without a writable formal. -/
def Payload.LocalMatch (p : Payload) (table : ScalarProcedures.LocalTable) (id : Nat) : Prop :=
  ∃ entry, table.entry id = some entry ∧ entry.signature = p.signature ∧ entry.summary = p.summary

def Payload.PackageMatch (p : Payload) (library : RoutineLibrary) (id : Nat) (routine : RoutineEffects) : Prop :=
  ∃ entry, library.procedureAt id = some entry ∧ entry.signature = p.signature ∧
    entry.summary = p.summary ∧ entry.effects = routine.effects

def Payload.runLocal (p : Payload) (identity : Nat) (ctx : ParseContext)
    (env : Statements.Environment) (layout : FrameLayout) (s : Runtime) : Option Runtime := do
  let inputs ← p.evaluateInputs (callerAt ctx) (env.functions.bodies s.shared.globals) (s.state layout)
  let result ← env.procedures.invoke identity s.world inputs
  let shared ← checkedSharedOutputs layout p.outputs result.outputs s.shared
  return s.finishProcedure shared result

def Payload.runPackage (p : Payload) (identity : Nat) (ctx : ParseContext)
    (env : Statements.Environment) (layout : FrameLayout) (s : Runtime) : Option Runtime := do
  let inputs ← p.evaluateInputs (callerAt ctx) (env.functions.bodies s.shared.globals) (s.state layout)
  let entry ← env.library.procedureAt identity
  let (globals, result) ← entry.run s.world s.shared.globals inputs
  let shared ← checkedSharedOutputs layout p.outputs result.outputs {s.shared with globals}
  return s.finishProcedure shared result

private theorem finish_fits {p : Payload} {state : Runtime} {ctx : ParseContext}
    {layout : FrameLayout} {schema : StateSchema} {incoming stores : Flow} {shared : SharedState}
    {result : ScalarProcedures.Return}
    (fit : state.Fits ctx layout schema incoming) (path : stores.path = incoming.path)
    (globalFit : schema.Fits shared.globals)
    (declared : Integer.Fits ctx.analysis.declared (shared.view layout).integers)
    (scalars : Integer.Fits stores.scalars (shared.view layout).integers)
    (returned : result.Fits p.outputTypes p.summary state.world) :
    (state.finishProcedure shared result).Fits ctx layout schema (p.afterCall stores) ∧
      ProcedureEffects.Extension state.inputValid (p.summary.outputAt incoming.path)
        state.effects (state.finishProcedure shared result).effects := by
  have allows := p.summary.afterCall_allows fit.allowed.1 returned.2.2
  refine ⟨⟨globalFit, declared, fit.strings, ⟨?_, scalars⟩, ?_⟩,
    p.summary.call_extension fit.allowed.1 returned.2.2⟩
  · change (p.summary.afterCall stores.path).Allows state.inputValid state.input.length
      ((state.effects ++ result.events).contains .reject)
    rw [path]
    exact allows
  · intro event member
    exact (List.mem_append.mp member).elim (fit.effects event) (returned.2.1 event)

/-- Evaluation of all source inputs precedes the one partial invocation. Its
successful result supplies the exact formal copybacks and ordered event suffix. -/
theorem Payload.local_execution {p : Payload} {identity : Nat} {file : OriginalFile}
    {ctx : ParseContext} {env : Statements.Environment} {layout : FrameLayout}
    {schema : StateSchema} {reference : Frame} {flow : Flow} {checks : List Obligation}
    (original : OriginalArguments file (callerAt ctx) p.inputs)
    (checked : p.check (callerAt ctx) (env.functions.bodies reference) flow = some checks)
    (functions : env.functions.Valid schema) (procedures : env.procedures.Valid)
    (matched : p.LocalMatch env.procedures identity)
    (valid : schema.Valid) (frame : layout.Context schema ctx.analysis) (bounded : flow.path.Bounded)
    {s : Runtime} (fits : s.Fits ctx layout schema flow) :
    ∃ out, p.runLocal identity ctx env layout s = some out ∧
      out.Fits ctx layout schema (p.afterCall (p.afterLocal flow)) ∧
      ProcedureEffects.Extension s.inputValid (p.summary.outputAt flow.path) s.effects out.effects ∧
      ChangesOnly (globalCells layout (p.outputs.map ScalarProcedures.targetCell)) s.shared.globals out.shared.globals := by
  have permission : (callerAt ctx).Allows flow (s.state layout) :=
    ⟨trivial, fits.strings, s.effects.contains .reject, fits.allowed⟩
  obtain ⟨inputs, evaluated, args⟩ := p.inputs_evaluated original checked
    (env.functions.bodies_declarations reference s.shared.globals)
    (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready functions).sound fits.globals hit _) permission
  obtain ⟨entry, found, signature, summary⟩ := matched
  have inputFit : ArgumentsFit (ScalarProcedures.inputTypes entry.signature.formals) inputs := by
    rw [signature]
    exact args
  obtain ⟨result, _, invoked, returned⟩ := ScalarProcedures.LocalTable.invocation procedures found (fits.world bounded) inputFit
  rw [signature, summary] at returned
  let next := copySharedOutputs layout p.outputs result.outputs s.shared
  have targets := (Payload.checked checked).2.1
  have copied := sharedOutputs_fits frame valid fits.globals fits.declared fits.allowed.2 targets returned.1
  have post := finish_fits (p := p) (shared := next) fits (ScalarProcedures.afterTargets_path ..)
    copied.1 copied.2.1 copied.2.2 returned
  refine ⟨s.finishProcedure next result, ?_, post.1, post.2,
    copySharedOutputs_changes layout p.outputs result.outputs s.shared⟩
  simp only [runLocal, Option.bind_eq_bind, evaluated, Option.bind_some, invoked, checkedSharedOutputs_agrees targets returned.1]
  rfl

/-- The same package invocation supplies its hidden writes, formal copybacks
and fresh events. The source's scalar resets retain the existing order. -/
theorem Payload.package_execution {p : Payload} {identity : Nat} {file : OriginalFile}
    {ctx : ParseContext} {env : Statements.Environment} {layout : FrameLayout}
    {schema : StateSchema} {reference : Frame} {flow : Flow} {checks : List Obligation} {routine : RoutineEffects}
    (original : OriginalArguments file (callerAt ctx) p.inputs)
    (checked : p.check (callerAt ctx) (env.functions.bodies reference) flow = some checks)
    (functions : env.functions.Valid schema) (procedures : env.library.ValidProcedures schema)
    (matched : p.PackageMatch env.library identity routine)
    (valid : schema.Valid) (frame : layout.Context schema ctx.analysis) (bounded : flow.path.Bounded)
    {s : Runtime} (fits : s.Fits ctx layout schema flow) :
    ∃ out, p.runPackage identity ctx env layout s = some out ∧
      out.Fits ctx layout schema (p.afterCall (p.afterPackage ctx layout routine.effects.writes flow)) ∧
      ProcedureEffects.Extension s.inputValid (p.summary.outputAt flow.path) s.effects out.effects ∧
      ChangesOnly (p.allWrites layout routine.effects.writes) s.shared.globals out.shared.globals := by
  have permission : (callerAt ctx).Allows flow (s.state layout) :=
    ⟨trivial, fits.strings, s.effects.contains .reject, fits.allowed⟩
  obtain ⟨inputs, evaluated, args⟩ := p.inputs_evaluated original checked
    (env.functions.bodies_declarations reference s.shared.globals)
    (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready functions).sound fits.globals hit _) permission
  obtain ⟨entry, found, signature, summary, footprint⟩ := matched
  have source := procedures identity entry found
  obtain ⟨outGlobals, result, invoked, returnedFit, returns⟩ := source.sound s.world (fits.world bounded)
    s.shared.globals fits.globals inputs (signature.symm ▸ args)
  rw [signature, summary] at returns
  have valuesFit := returns.1
  let middle : SharedState := {s.shared with globals := outGlobals}
  let final := copySharedOutputs layout p.outputs result.outputs middle
  let writes := p.allWrites layout routine.effects.writes
  have changes : ChangesOnly routine.effects.writes s.shared.globals outGlobals :=
    footprint ▸ source.writes s.world s.shared.globals inputs outGlobals result invoked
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
  have post := finish_fits (p := p) (stores := p.afterPackage ctx layout routine.effects.writes flow)
    (shared := final) fits (ScalarProcedures.afterTargets_path ..) copied.1 copied.2.1 finalFlow.2 returns
  refine ⟨s.finishProcedure final result, ?_, post.1, post.2, ?_⟩
  · simp only [runPackage, Option.bind_eq_bind, evaluated, found, invoked, Option.bind_some, checkedSharedOutputs_agrees targets valuesFit]
    rfl
  · exact changesOnly_sequence changes (copySharedOutputs_changes layout p.outputs result.outputs middle)

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
