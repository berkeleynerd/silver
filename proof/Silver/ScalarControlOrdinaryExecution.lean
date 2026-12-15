module

public import Silver.ScalarControlOrdinaryGuards

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate BodyNative Compose ApplicationPackages ControlBlocks Packages

theorem local_layout {site layout} (caller : ProcedureCallNative.CallerFrame site layout)
    (role : site.catalog.role ≠ .packageRoutine ∧ site.catalog.role ≠ .protectedAction) : layout = Initializers.localLayout := by
  cases caller with
  | main | closed => rfl
  | packageBody _ packageRole _ _ _ => exact False.elim (role.1 packageRole)
  | protectedAction _ actionRole _ _ _ => exact False.elim (role.2 actionRole)

theorem loop_domain {ctx before inside bounds definite}
    (incoming : ReaderDomain ctx before) (path : inside.path.Bounded) :
    ReaderDomain ctx (Loop.exitFacts ctx before inside bounds definite) := by
  let widened : ReaderDomain ctx (before.widen ctx.scalarNames) := ⟨Loop.widenedCompatible incoming.cells, incoming.path⟩
  unfold Loop.exitFacts
  split
  · exact incoming
  · cases definite
    · exact widened.withPath (PathFacts.Context.join_bounded incoming.path path)
    · exact widened.withPath path

theorem loop_result {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (localFrame : p.Local scope) (entry : p.Entry scope before)
    (positive : (Loop.statement .ordinary (p.loopSite scope before) (loopChildren run scope)).scan.position ≠ 0) :
    Result p .loopBody scope before (Loop.statement .ordinary (p.loopSite scope before) (loopChildren run scope)) := by
  let s := p.loopSite scope before
  let out := Loop.statement .ordinary s (loopChildren run scope)
  obtain ⟨r, source⟩ := Loop.source positive
  let inner := p.innerScope scope before r
  let inside := run (.read .endOnly) inner (s.enter r)
  obtain ⟨h, checked, _, space, entered⟩ :=
    entry.loopEntry localFrame.role localFrame.states source.opened (localFrame.flow _) (localFrame.lengths _)
  have child := sound (.read .endOnly) inner (s.enter r) (localFrame.inner before r) entered trivial source.exit_fields.2.2.2.2
  obtain ⟨code, body, props⟩ := child.original.decoded
  let full := Block.iteration (s.inner r) (scope.ctx.scalarNames.length + 1) h code .empty
  have decoded := source.composed checked entry.ready.scalars.count space entry.mode (entry.ready.scalars.body entry.mode)
    entry.compatible.count entered.readers body
  have scopes : full.LoopScopes scope.ctx :=
    ⟨⟨s.row r.bounds, rfl⟩, props.1, trivial⟩
  have layout := local_layout entry.caller localFrame.role
  have locals : full.LocalBinders p.layout := layout ▸ full.localBinders
  have permit : (s.enter r).allowProcedureCalls = before.allowProcedureCalls := (checked.entered entry.compatible.count).2.1
  have disabled : (before.allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])) →
      full.NoProcedures := by
    intro absent
    refine ⟨props.2.2.1 ?_, trivial⟩
    change (s.enter r).allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])
    rw [permit]
    exact absent
  refine ⟨⟨?_, ?_, ?_, Nat.le_of_lt source.advanced⟩, fun _ => source.advanced,
    ⟨full, decoded, scopes, locals, disabled, props.2.2.2, trivial⟩⟩
  · rw [source.ended]
    exact fixedAfter_result_bound file.prefixBytes _ ";" false (by decide)
  · rw [source.exit_fields.1]
    exact loop_domain (inside := inside.scan.facts) ⟨entry.compatible, entry.path⟩ child.returned.facts.path
  · have input := congrArg ApplicationScan.allowProcedureCalls checked.input
    exact source.exit_fields.2.2.2.1.trans input

theorem OriginalBody.transition_sound {file} {p : OriginalBody file} {run : BodyReader} (prior : p.SoundCalls run) :
    p.SoundCalls (p.transition run) := by
  intro routine scope before place entry selected accepted
  cases routine with
  | statement => exact dispatch_result prior place entry accepted
  | loopBody => exact loop_result prior place entry accepted
  | conditional => exact conditional_result prior place entry selected accepted
  | alternative => exact alternative_result prior place entry accepted
  | tailModel stop => exact tail_model_result prior place entry stop accepted
  | tail stop =>
    have earlier := prior (.tailModel stop) scope before place entry trivial accepted
    exact ⟨earlier.returned, earlier.advanced, earlier.original⟩
  | read stop => exact read_result prior place entry stop accepted

/-- Simultaneous induction covers every accepted execution depth and each
mutually recursive native routine. Every child result, guard, loop scope and
tail is reconstructed from its parsed bytes. -/
theorem OriginalBody.executeFuel_sound {file} (p : OriginalBody file) (fuel : Nat) :
    p.SoundCalls (p.executeFuel fuel) := by
  induction fuel with
  | zero =>
    intro routine scope before _ _ _ accepted
    exact False.elim (accepted rfl)
  | succ _ prior => exact p.transition_sound prior

/-- Ordinary Read_Body physically enables Basic_Body's default procedure
argument. Closed local functions still exclude every procedure via their
actual empty local table. -/
theorem OriginalBody.ordinary_read {file} (p : OriginalBody file) {scope before stop fuel}
    (localFrame : p.Local scope) (entry : p.Entry scope before) (enabled : before.allowProcedureCalls = true)
    (positive : (p.executeFuel fuel (.read stop) scope before).scan.position ≠ 0) :
    let out := p.executeFuel fuel (.read stop) scope before
    p.Decode scope before out ∧ p.Entry scope out ∧ out.allowProcedureCalls = true ∧ before.scan.position < out.scan.position := by
  have result := p.executeFuel_sound fuel (.read stop) scope before localFrame entry trivial positive
  exact ⟨OriginalBody.Reading.decode result.original, result.returned.entry localFrame entry,
    result.returned.flag.trans enabled, result.advanced rfl⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
