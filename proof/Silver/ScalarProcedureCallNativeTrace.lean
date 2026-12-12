module

public import Silver.ScalarProcedureCallNativeOriginal

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings Packages ApplicationPackages ExpressionFunctions
open ApplicationPackageFrameLayout ApplicationPackageObjectRows ApplicationPackageEffects

/-- The complete resolved call and semicolon, independent of which enclosing
statement branch selected it. Application_Basic resolves acquiring calls before
Basic_Body's selector runs, while both routes execute these same native steps. -/
structure CallTrace {file} (s : Sources file) (c : Invocation) (out : ApplicationScan) where
  start : Frame
  parsed : Frame
  entries : List Written
  checked : ApplicationScan
  enabled : c.site.before.allowProcedureCalls = true
  header : HeadAt c.site.text c.site.ctx c.site.catalog c.site.locals c.site.before.scan.position c.id c.after
  headStart : file.first ≤ c.after
  headBound : c.after ≤ file.prefixBytes.length + 1
  originBound : c.site.before.scan.position ≤ c.site.text.bytes.length + 1
  call : CallAt c (originalRead s) start parsed entries checked (run c (originalRead s))
  semicolon : out = {run c (originalRead s) with
    scan := bodyToken c.site.text.bytes (run c (originalRead s)).scan (.symbol ";")}
  advances : c.site.before.scan.position < out.scan.position

def Trace.callTrace {file} {s : Sources file} {c out} (t : Trace s c out) : CallTrace s c out :=
  ⟨t.start, t.parsed, t.entries, t.checked, t.enabled, t.header,
    t.headStart, t.headBound, t.originBound, t.call, t.semicolon, t.advances⟩

attribute [local irreducible] run

/-- Explicit copy-out and visible private-state resets have the same flow
meaning for both native caller branches. No fallback-selector fact is needed. -/
theorem CallTrace.flow {file} {s : Sources file} {c out} (t : CallTrace s c out) (context : Context s c.site)
    {layout} (caller : CallerFrame c.site layout) :
    c.site.ctx.flow out.scan.facts = outFlow c.site layout (c.payload s t.parsed.rows) c.id := by
  have actual := (checked_payload s context t.headStart t.headBound t.call).1
  have fields := congrArg (fun scan : ApplicationScan => scan.scan.facts) t.semicolon
  have sameFacts := fields.trans (bodyToken_facts _ _ _)
  apply Eq.trans (congrArg c.site.ctx.flow sameFacts)
  cases id : c.id with
  | localProcedure i => exact t.call.local_flow id actual rfl rfl context.count
  | libraryProcedure i =>
    cases caller with
    | main _ _ own earlier => exact t.call.main_flow id context actual rfl rfl own earlier
    | closed role =>
      have valid := (resolve_post t.originBound ((resolve_iff t.originBound).mpr t.header)).2.2
      simp [validHead, id, role] at valid
    | packageBody bound role declarations fields hidden =>
      exact t.call.package_flow id role context actual rfl rfl bound declarations fields hidden
    | protectedAction _ role _ _ _ => exact False.elim (t.header.not_protectedAction t.originBound role)

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
