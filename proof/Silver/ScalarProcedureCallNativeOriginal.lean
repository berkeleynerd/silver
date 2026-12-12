module

public import Silver.ScalarProcedureCallNativeSeparation
public import Silver.ScalarProcedureCallNativeMasks
public import Silver.ScalarProcedureCallNativeTransfer

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings Packages ApplicationPackages ExpressionFunctions
open ApplicationPackageFrameLayout ApplicationPackageObjectRows ApplicationPackageEffects

/-- Original caller-frame facts used by the native visible reset. Main and
closed local bodies execute on the local layout. Package bodies and protected
actions retain their actual global slots and their distinct catalogue roles. -/
inductive CallerFrame (site : Site) : FrameLayout → Prop
  | main (first : Nat) : site.catalog.role = .main → ApplicationPackageMain.ScalarsFrom first site.ctx.scalarNames →
    (∀ state ∈ site.catalog.library.states, state.name.first < first) → CallerFrame site Initializers.localLayout
  | closed : site.catalog.role = .closedLocal → CallerFrame site Initializers.localLayout
  | packageBody (bound : Nat) : site.catalog.role = .packageRoutine → OrdinaryState.StateNames site.text.bytes site.catalog.library.states →
    ScalarStateFields site.catalog.library.states site.ctx.scalarNames →
    (∀ slot identity, (layout bound site.catalog.library site.ctx).integers slot = .global identity →
      ¬OriginalLookup site.text.bytes site.ctx (.integer slot) →
      (site.ctx.flow site.before.scan.facts).scalars slot = site.ctx.analysis.declared slot) →
    CallerFrame site (layout bound site.catalog.library site.ctx)
  | protectedAction (bound : Nat) : site.catalog.role = .protectedAction → OrdinaryState.StateNames site.text.bytes site.catalog.library.states →
    ScalarStateFields site.catalog.library.states site.ctx.scalarNames →
    (∀ slot identity, (layout bound site.catalog.library site.ctx).integers slot = .global identity →
      ¬OriginalLookup site.text.bytes site.ctx (.integer slot) →
      (site.ctx.flow site.before.scan.facts).scalars slot = site.ctx.analysis.declared slot) →
    CallerFrame site (layout bound site.catalog.library site.ctx)

theorem CallerFrame.placement {site layout} (frame : CallerFrame site layout)
    (notAction : site.catalog.role ≠ .protectedAction) : Placement site layout := by
  cases frame with
  | main | closed => exact .localRows
  | packageBody bound role _ _ _ => exact .packageRows bound role
  | protectedAction _ role _ _ _ => exact False.elim (notAction role)

def SignatureAt (site : Site) (sig : ScalarProcedures.Signature) : Identity → Prop
  | .localProcedure id => 0 < id ∧ id ≤ site.locals.items.length ∧
      sig = ProcedureBindings.signatureModel site.locals (ProcedureBindings.signature site.locals id) site.ctx.arrayTypes
  | .libraryProcedure id => 0 < id ∧ id ≤ site.catalog.library.completed ∧
      (site.catalog.library.routineAt id).kind = .procedure ∧
      (site.catalog.library.routineAt id).signature site.catalog.library = .procedure sig

theorem original_signature {c : Invocation} {position}
    (head : HeadAt c.site.text c.site.ctx c.site.catalog c.site.locals position c.id c.after) :
    SignatureAt c.site (semanticSignature c.site.catalog c.site.locals c.head c.site.ctx.arrayTypes) c.id := by
  rcases head with ⟨i, direct, protectedRow⟩ | ⟨_, ref, pre, _, _, chosen, _⟩
  · obtain ⟨positive, active, _, kind, _⟩ := protectedRow.slot
    rw [direct]
    exact ⟨positive, active, kind, by rw [Invocation.head, direct]; exact library_signature _ _ _ _ _ kind⟩
  · cases id : c.id with
    | localProcedure i =>
      rw [id] at chosen
      cases pre <;> simp only [Selected] at chosen
      exact ⟨chosen.positive, chosen.active, by rw [Invocation.head, id]; exact local_signature ..⟩
    | libraryProcedure i =>
      rw [id] at chosen
      cases pre <;> simp only [Selected] at chosen
      exact ⟨chosen.1.positive, chosen.1.active, chosen.2.2, by rw [Invocation.head, id]; exact library_signature _ _ _ _ _ chosen.2.2⟩

def outFlow (site : Site) (frame : FrameLayout) (p : ProcedureCall.Payload) : Identity → Flow
  | .localProcedure _ => p.afterCall (p.afterLocal (site.ctx.flow site.before.scan.facts))
  | .libraryProcedure i =>
    p.afterCall (p.afterPackage site.ctx frame ((site.catalog.library.routineAt i).effects site.catalog.library).writes
      (site.ctx.flow site.before.scan.facts))

structure Trace {file} (s : Sources file) (c : Invocation) (out : ApplicationScan) where
  start : Frame
  parsed : Frame
  entries : List Written
  checked : ApplicationScan
  selected : Basic.kind c.site.text.bytes c.site.ctx c.site.before.scan = .assignment
  enabled : c.site.before.allowProcedureCalls = true
  header : HeadAt c.site.text c.site.ctx c.site.catalog c.site.locals c.site.before.scan.position c.id c.after
  headStart : file.first ≤ c.after
  headBound : c.after ≤ file.prefixBytes.length + 1
  originBound : c.site.before.scan.position ≤ c.site.text.bytes.length + 1
  call : CallAt c (originalRead s) start parsed entries checked (run c (originalRead s))
  semicolon : out = {run c (originalRead s) with
    scan := bodyToken c.site.text.bytes (run c (originalRead s)).scan (.symbol ";")}
  advances : c.site.before.scan.position < out.scan.position

attribute [local irreducible] run stateUnion Identity.hiddenReads Identity.hiddenWrites

theorem Trace.effects {file} {s : Sources file} {c out} (t : Trace s c out) :
    out.reads = stateUnion (t.entries.foldl (fun prior r => stateUnion prior r.actual.reads) c.site.before.reads)
        (c.id.hiddenReads c.site.catalog.library) ∧
    out.writes = stateUnion c.site.before.writes t.parsed.writes := by
  exact ⟨(congrArg ApplicationScan.reads t.semicolon).trans t.call.mask_equations.1,
    (congrArg ApplicationScan.writes t.semicolon).trans t.call.mask_equations.2⟩

theorem Trace.callees {file} {s : Sources file} {c out} (t : Trace s c out) :
    let actuals := t.entries.foldl (fun prior r => unionCallees prior r.actual.directCallees) c.site.before.directCallees
    out.directCallees = match c.id with
      | .localProcedure _ => actuals
      | .libraryProcedure i => actuals.set (i - 1) true :=
  (congrArg ApplicationScan.directCallees t.semicolon).trans t.call.callee_equation

theorem Trace.callee_width {file} {s : Sources file} {c out} (t : Trace s c out)
    (prior : c.site.before.directCallees.length = maxRoutines) : out.directCallees.length = maxRoutines :=
  (congrArg (fun scan : ApplicationScan => scan.directCallees.length) t.semicolon).trans (t.call.callee_width prior)

theorem Trace.runtimeEffects {file} {s : Sources file} {c out} (t : Trace s c out) :
    effectFields out = (effectFields c.site.before).afterCall c.site.before.scan.facts.path c.item.effects ∧
      argumentReads out = t.entries.foldl ArgumentReads.add (argumentReads c.site.before) := by
  exact ⟨(congrArg effectFields t.semicolon).trans t.call.transfer.1,
    (congrArg argumentReads t.semicolon).trans t.call.transfer.2⟩

theorem Trace.flow {file} {s : Sources file} {c out} (t : Trace s c out) (context : Context s c.site)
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
    | packageBody bound role declarations fields hidden => exact t.call.package_flow id role context actual rfl rfl bound declarations fields hidden
    | protectedAction _ role _ _ _ => exact False.elim (t.header.not_protectedAction t.originBound role)

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
open Compose Predicate PackageBindings Packages ApplicationPackages ExpressionFunctions ProcedureCallNative

/-- The physical statement selects one original callee and its semicolon. Its
payload is determined by the stored formal slots and their original spans. -/
inductive Original {file} (s : Sources file) : ProcedureCallNative.Site → Identity → Payload → ApplicationScan → Prop
  | statement {c : Invocation} {out} (trace : Trace s c out) :
    Original s c.site c.id (c.payload s trace.parsed.rows) out

theorem Original.runtimeFields {file} {s : Sources file} {site id payload out}
    (original : Original s site id payload out) :
    effectFields out = (effectFields site.before).afterCall site.before.scan.facts.path payload.effects := by
  cases original with
  | statement trace => exact trace.runtimeEffects.1

theorem original_of_attempt {file} (s : Sources file) {site out} (text : site.text = file.text)
    (selected : Basic.kind site.text.bytes site.ctx site.before.scan = .assignment)
    (started : file.first ≤ site.before.scan.position) (bounded : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (returned : attempt site (originalRead s) = some out) (positive : out.scan.position ≠ 0) :
    ∃ id p, Original s site id p out := by
  have bytes : site.text.bytes = file.prefixBytes := congrArg (fun t : Text => t.bytes) text
  have limit : site.before.scan.position ≤ site.text.bytes.length + 1 := bytes ▸ bounded
  obtain ⟨enabled, id, after, start, parsed, entries, checked, head, body, semicolon, advances⟩ :=
    attempt_original limit returned positive
  have span := resolve_post limit ((resolve_iff limit).mpr head)
  let t : Trace s ⟨site, id, after⟩ out :=
    ⟨start, parsed, entries, checked, selected, enabled, head, Nat.le_trans started (Nat.le_of_lt span.1),
      bytes ▸ span.2.1, limit, body, semicolon, advances⟩
  exact ⟨id, _, .statement t⟩

theorem original_of_dispatch {file} (s : Sources file) {ctx catalog locals before scalar other chosen}
    (present : before.scan.position ≠ 0) (selected : Basic.kind file.prefixBytes ctx.model before.scan = .assignment)
    (started : file.first ≤ before.scan.position) (bounded : before.scan.position ≤ file.prefixBytes.length + 1)
    (early : attempt (siteAt file ctx catalog locals before) (originalRead s) = some chosen)
    (accepted : (dispatch file ctx catalog locals before scalar (originalRead s) other).scan.position ≠ 0) :
    ∃ id p, Original s (siteAt file ctx catalog locals before) id p
      (dispatch file ctx catalog locals before scalar (originalRead s) other) := by
  rw [dispatch_returned present selected early] at accepted ⊢
  exact original_of_attempt s rfl selected started bounded early accepted

structure OriginalFacts {file} (s : Sources file) (site : ProcedureCallNative.Site) (id : Identity) (p : Payload)
    (out : ApplicationScan) (layout : FrameLayout) (prior : Prefix) : Prop where
  signature : SignatureAt site p.signature id
  arguments : OriginalArguments file (callerAt site.ctx) p.inputs
  checked : p.check (callerAt site.ctx) (s.bodies site.catalog) (site.ctx.flow site.before.scan.facts) =
    some (p.obligations (callerAt site.ctx) (s.bodies site.catalog) (site.ctx.flow site.before.scan.facts))
  discharged : Predicate.discharged (p.obligations (callerAt site.ctx) (s.bodies site.catalog) (site.ctx.flow site.before.scan.facts)) = true
  flow : site.ctx.flow out.scan.facts = outFlow site layout p id
  trace : ∃ after, ∃ t : Trace s ⟨site, id, after⟩ out, p = (Invocation.mk site id after).payload s t.parsed.rows ∧
    Apart s ⟨site, id, after⟩ t.parsed.rows layout prior

theorem Original.facts {file} {s : Sources file} {site id p out} (original : Original s site id p out)
    (context : Context s site) {layout} (caller : CallerFrame site layout) {prior : Prefix}
    (stored : prior.StoredReads site.catalog.library) : OriginalFacts s site id p out layout prior := by
  cases original with
  | @statement c out t =>
    obtain ⟨_, args, checked⟩ := checked_payload s context t.headStart t.headBound t.call
    exact ⟨original_signature t.header, args, checked, Payload.discharged checked, t.flow context caller,
      c.after, t, rfl, t.call.apart s context t.headStart t.headBound
        (caller.placement (t.header.not_protectedAction t.originBound)) prior stored⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
