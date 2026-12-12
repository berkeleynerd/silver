module

public import Silver.ProtectedApplicationBasicOriginal
public import Silver.ScalarControlProcedureTables

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed ControlNative ProcedureCallNative ExpressionFunctions

attribute [local irreducible] ProcedureCallNative.run ProcedureCallNative.originalRead originalCalls

/-- The resolved native head determines the callable slot and its complete
summary, including the protected-qualified and acquiring ordinary routes. -/
theorem procedure_selected {file : OriginalFile} (site : BasicStatement.Site file)
    (id : Identity) (after : Nat) (rows : Nat → ProcedureCallNative.Actual)
    (bound : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (head : HeadAt file.text site.ctx.model site.catalog site.locals site.before.scan.position id after) :
    let c : Invocation := ⟨site.procedure, id, after⟩
    (ProcedureTables.mk site.locals site.catalog.library site.ctx.model.arrayTypes site.catalog.role).selected
      (ProcedureCall.originalStatement site.procedure (c.payload site.sources rows) id) := by
  let c : Invocation := ⟨site.procedure, id, after⟩
  change (ProcedureTables.mk c.site.locals c.site.catalog.library c.site.ctx.arrayTypes c.site.catalog.role).selected
    (ProcedureCall.originalStatement c.site (c.payload site.sources rows) c.id)
  have signature := original_signature (c := c) head
  have visible := (resolve_post bound ((resolve_iff bound).mpr head)).2.2
  change validHead c.site.catalog c.site.locals (some (c.id, c.after)) = true at visible
  cases chosen : c.id with
  | localProcedure i =>
    rw [chosen] at signature
    rw [chosen] at visible
    refine ⟨(decide_eq_true_eq.mp visible).1, signature.1, signature.2.1, signature.2.2, ?_⟩
    change ProcedureEffects.ofMetadata c.item.effects = _
    rw [Invocation.item, Invocation.head, chosen]
    rfl
  | libraryProcedure i =>
    rw [chosen] at signature
    rw [chosen] at visible
    refine ⟨(decide_eq_true_eq.mp visible).1, signature.1, signature.2.1, signature.2.2.1,
      signature.2.2.2, rfl, ?_⟩
    change ProcedureEffects.ofMetadata c.item.effects = _
    rw [Invocation.item, Invocation.head, chosen]
    rfl

private theorem resolved_flow {file} {s : Sources file} {c : Invocation}
    (context : Context s c.site) {layout} (caller : CallerFrame c.site layout)
    (head : HeadAt c.site.text c.site.ctx c.site.catalog c.site.locals c.site.before.scan.position c.id c.after)
    (started : file.first ≤ c.after) (bounded : c.after ≤ file.prefixBytes.length + 1)
    (originBound : c.site.before.scan.position ≤ c.site.text.bytes.length + 1)
    {start parsed entries checked result}
    (source : CallAt c (originalRead s) start parsed entries checked result) :
    c.site.ctx.flow result.scan.facts = outFlow c.site layout (c.payload s parsed.rows) c.id := by
  have actual := (checked_payload s context started bounded source).1
  cases chosen : c.id with
  | localProcedure i => exact source.local_flow chosen actual rfl rfl context.count
  | libraryProcedure i =>
    cases caller with
    | main _ _ own earlier => exact source.main_flow chosen context actual rfl rfl own earlier
    | closed role =>
      have valid := (resolve_post originBound ((resolve_iff originBound).mpr head)).2.2
      simp [validHead, chosen, role] at valid
    | packageBody bound role declarations fields hidden =>
      exact source.package_flow chosen role context actual rfl rfl bound declarations fields hidden
    | protectedAction _ role _ _ _ => exact False.elim (head.not_protectedAction originBound role)

/-- Setting the outer acquisition flag leaves the native procedure's semantic
flow and effect fields intact. Its copybacks and hidden-state resets come from
the actual checked formal traversal. -/
theorem procedure_flow {file : OriginalFile} (site : BasicStatement.Site file)
    (context : Context site.sources site.procedure) {layout}
    (caller : CallerFrame site.procedure layout)
    (id : Identity) (after : Nat)
    (head : HeadAt file.text site.ctx.model site.catalog site.locals site.before.scan.position id after)
    (started : file.first ≤ after) (bounded : after ≤ file.prefixBytes.length + 1)
    (originBound : site.before.scan.position ≤ file.prefixBytes.length + 1)
    {start parsed entries checked}
    (source : CallAt ⟨site.procedure, id, after⟩ (originalRead site.sources)
      start parsed entries checked ((originalCalls site).procedure id after)) :
    let c : Invocation := ⟨site.procedure, id, after⟩
    site.ctx.model.flow (called (originalCalls site) (frame site) id after).scan.facts =
      outFlow site.procedure layout (c.payload site.sources parsed.rows) id := by
  let c : Invocation := ⟨site.procedure, id, after⟩
  change site.ctx.model.flow (bodyToken file.prefixBytes
    ((originalCalls site).procedure id after).scan (.symbol ";")).facts = _
  rw [bodyToken_facts]
  exact resolved_flow context caller head started bounded originBound source

/-- A successful concrete procedure callback checks its own inputs and
copybacks, selects the source-checked library slot and executes from the current
fitting store. This includes acquiring calls whose output tuple is empty. -/
theorem procedure_execute {file : OriginalFile} (site : BasicStatement.Site file)
    (context : Context site.sources site.procedure) {layout}
    (caller : CallerFrame site.procedure layout)
    (start : file.first ≤ site.before.scan.position)
    (bound : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (id : Identity) (after : Nat)
    (resolved : resolver.eval (frame site).text (frame site).ctx (frame site).catalog
      (frame site).procedures (frame site).input.scan.position = some (id, after))
    (accepted : (procedure.eval (originalCalls site) (frame site) id after).scan.position ≠ 0)
    {env : Statements.Environment} {reference : ScalarFunctions.Frame} {schema}
    (same : site.sources.bodies site.catalog = env.functions.bodies reference)
    (tables : (ProcedureTables.mk site.locals site.catalog.library site.ctx.model.arrayTypes site.catalog.role).Matches env)
    (functions : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema)
    (valid : schema.Valid) (frame : layout.Context schema site.ctx.model.analysis)
    {state : Statements.Runtime}
    (fits : state.Fits site.ctx.model layout schema (site.ctx.model.flow site.before.scan.facts)) :
    ∃ (payload : ProcedureCall.Payload) (out : Statements.Runtime),
      payload.check (callerAt site.ctx.model) (env.functions.bodies reference) (site.ctx.model.flow site.before.scan.facts) =
        some (payload.obligations (callerAt site.ctx.model) (env.functions.bodies reference) (site.ctx.model.flow site.before.scan.facts)) ∧
      discharged (payload.obligations (callerAt site.ctx.model) (env.functions.bodies reference)
        (site.ctx.model.flow site.before.scan.facts)) = true ∧
      (ProcedureCall.originalStatement site.procedure payload id).run site.ctx.model env layout state = some out ∧
      out.Fits site.ctx.model layout schema (site.ctx.model.flow (called (originalCalls site) (ApplicationBasic.frame site) id after).scan.facts) ∧
      ProcedureEffects.Extension state.inputValid (payload.summary.outputAt (site.ctx.model.flow site.before.scan.facts).path)
        state.effects out.effects := by
  obtain ⟨head, entered, parsed, entries, checked, source⟩ := original_procedure site id after bound resolved accepted
  have limits := resolve_post bound ((resolve_iff bound).mpr head)
  have first : file.first ≤ after := Nat.le_trans start (Nat.le_of_lt limits.1)
  let c : Invocation := ⟨site.procedure, id, after⟩
  let payload := c.payload site.sources parsed.rows
  obtain ⟨_, original, checkedPayload⟩ := checked_payload site.sources context first limits.2.1 source
  change ProcedureCall.OriginalArguments file (callerAt site.ctx.model) payload.inputs at original
  change payload.check (callerAt site.ctx.model) (site.sources.bodies site.catalog)
    (site.ctx.model.flow site.before.scan.facts) = some (payload.obligations (callerAt site.ctx.model)
      (site.sources.bodies site.catalog) (site.ctx.model.flow site.before.scan.facts)) at checkedPayload
  rw [same] at checkedPayload
  have matched := tables.call (procedure_selected site id after parsed.rows bound head)
  let call := ProcedureCall.originalStatement site.procedure payload id
  have arguments : ProcedureCall.OriginalArguments file (callerAt site.ctx.model) call.payload.inputs := by
    rw [ProcedureCall.originalStatement_payload]
    exact original
  have checks : call.payload.check (callerAt site.ctx.model) (env.functions.bodies reference)
      (site.ctx.model.flow site.before.scan.facts) = some (payload.obligations (callerAt site.ctx.model)
        (env.functions.bodies reference) (site.ctx.model.flow site.before.scan.facts)) := by
    rw [ProcedureCall.originalStatement_payload]
    exact checkedPayload
  obtain ⟨out, ran, fit, effects⟩ := ProcedureCall.Statement.executed (call := call) arguments checks
    functions callable matched valid frame context.within fits
  dsimp only [call] at effects
  rw [ProcedureCall.originalStatement_payload] at effects
  change out.Fits site.ctx.model layout schema
    ((ProcedureCall.originalStatement site.procedure payload id).after site.procedure.ctx layout
      (site.procedure.ctx.flow site.procedure.before.scan.facts)) at fit
  rw [ProcedureCall.originalStatement_flow] at fit
  have flow := procedure_flow site context caller id after head first limits.2.1 bound source
  refine ⟨payload, out, checkedPayload, ProcedureCall.Payload.discharged checkedPayload, ran, ?_, effects⟩
  rw [flow]
  exact fit

end Silver.Packages.ProtectedObjects.ApplicationBasic
