module

public import Silver.ScalarControlBasicDomain
public import Silver.ScalarProcedureCallNativeTrace
public import Silver.ScalarControlProcedureWritableFlow

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
open Predicate Compose ApplicationPackages PackageBindings Packages ProcedureCallNative
open ApplicationPackageEffects ApplicationPackageObjectRows

private def VisibleMutable (s : ProcedureCallNative.Site) : Prop :=
  ∀ i, 0 < i → i ≤ s.catalog.library.states.length → (s.catalog.library.stateAt i).kind = .integer →
    visibleState ApplicationPackageEffects.modelCalls s.text.bytes s.ctx s.catalog.library i = true →
    let name := (s.catalog.library.stateAt i).name
    (ScalarExpression.binding s.ctx.scalarNames (ScalarExpression.lookup s.text.bytes s.ctx.scalarNames name.first name.after)).mutable = true

private theorem packageMutable (s : ProcedureCallNative.Site)
    (fields : ScalarStateFields s.catalog.library.states s.ctx.scalarNames) : VisibleMutable s := by
  intro i positive active integer visible
  let name := (s.catalog.library.stateAt i).name
  let slot := ScalarExpression.lookup s.text.bytes s.ctx.scalarNames name.first name.after
  simp only [visibleState, ApplicationPackageEffects.modelCalls, integer, ite_true] at visible
  split at visible
  · contradiction
  · simp only [Bool.and_eq_true] at visible
    have present : slot ≠ 0 := of_decide_eq_true visible.1.1
    have same : (ScalarExpression.binding s.ctx.scalarNames slot).first = name.first := of_decide_eq_true visible.1.2
    have upper : slot ≤ s.ctx.scalarNames.length := ScalarExpression.lookup_bound ..
    have within : slot - 1 < s.ctx.scalarNames.length := by omega
    have member : ScalarExpression.binding s.ctx.scalarNames slot ∈ s.ctx.scalarNames := by
      simp only [ScalarExpression.binding, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within, Option.getD_some]
      exact List.getElem_mem within
    exact (fields _ member _ (s.catalog.library.stateAt_mem i positive active) same).2

private theorem finishedMutable {file} {s : Sources file} {c out layout id}
    (t : CallTrace s c out) (frame : CallerFrame c.site layout) (selected : c.id = .libraryProcedure id) :
    VisibleMutable c.site := by
  cases frame with
  | main _ _ own earlier =>
    intro i positive active int visible
    exact False.elim (Bool.noConfusion (visible.symm.trans
      (ApplicationPackageMain.private_integer_not_visible own earlier positive active int)))
  | closed role =>
    have valid := (resolve_post t.originBound ((resolve_iff t.originBound).mpr t.header)).2.2
    simp [validHead, selected, role] at valid
  | packageBody _ _ _ fields _ => exact packageMutable _ fields
  | protectedAction _ role _ _ _ => exact False.elim (t.header.not_protectedAction t.originBound role)

private theorem oneReset {site : ProcedureCallNative.Site} (visible : VisibleMutable site) (mask : StateSet)
    (scan : ApplicationScan) (i : Nat) (positive : 0 < i) (active : i ≤ site.catalog.library.states.length)
    (domain : ReaderDomain site.ctx scan.scan.facts) : ReaderDomain site.ctx (site.resetState mask scan i).scan.facts := by
  unfold Site.resetState
  dsimp only
  split
  · rename_i pre
    split
    · exact domain
    · exact domain.replace (visible i positive active pre.2.1 pre.2.2) _
  · exact domain

private theorem foldResets {site : ProcedureCallNative.Site} {holds : ApplicationScan → Prop} (mask : StateSet)
    (preserves : ∀ scan i, 0 < i → i ≤ site.catalog.library.states.length →
      holds scan → holds (site.resetState mask scan i))
    (indices : List Nat) (active : ∀ i ∈ indices, 0 < i ∧ i ≤ site.catalog.library.states.length)
    (scan : ApplicationScan) (domain : holds scan) : holds (indices.foldl (site.resetState mask) scan) := by
  induction indices generalizing scan with
  | nil => exact domain
  | cons i rest ih =>
    have first := active i List.mem_cons_self
    exact ih (fun j m => active j (List.mem_cons_of_mem _ m)) _
      (preserves scan i first.1 first.2 domain)

private theorem explicitDomain {file} {s : Sources file} {c : Invocation} {out}
    (context : ProcedureCallNative.Context s c.site) (t : CallTrace s c out) :
    ReaderDomain c.site.ctx t.checked.scan.facts := by
  let p := c.payload s t.parsed.rows
  obtain ⟨args, _, ok⟩ := checked_payload s context t.headStart t.headBound t.call
  have written := (ProcedureCall.Payload.checked ok).2.1
  obtain ⟨count, actual⟩ := t.call.explicit_flow args rfl context.count
  have samePath : t.checked.scan.facts.path = c.site.before.scan.facts.path :=
    (congrArg Flow.path actual).trans (ScalarProcedures.afterTargets_path ..)
  refine ⟨ScalarMetadata.overlayCompatible_of_preserved context.compatible count ?_, samePath ▸ context.within⟩
  intro i positive active immutable _ _
  have low := Nat.le_trans active context.base.size
  have fixed : c.site.ctx.analysis.mutable i = false := by
    simp only [ParseContext.analysis, ArrayViews.analysis, ArrayFlow.analysis, ArrayBindings.integerMutability,
      ArrayBindings.mutability_scalar _ _ low, ScalarMetadata.analysis, ScalarExpression.mutability,
      immutable, Bool.and_false]
  rw [← c.site.ctx.flow_scalar t.checked.scan.facts low, ← c.site.ctx.flow_scalar c.site.before.scan.facts low, actual]
  exact ScalarProcedures.afterTargets_unchanged written fixed

attribute [local irreducible] run originalRead Invocation.payload

/-- Explicit copy-out targets passed the checked writable test. Every visible
Integer private-state reset either selects the corresponding mutable package
declaration or is excluded by the original caller's scope. -/
theorem call_domain {file} {s : Sources file} {c out layout}
    (t : CallTrace s c out) (context : ProcedureCallNative.Context s c.site)
    (caller : CallerFrame c.site layout) :
    out.scan.position ≤ file.prefixBytes.length + 1 ∧ ReaderDomain c.site.ctx out.scan.facts := by
  rw [t.semicolon]
  constructor
  · have length := congrArg (fun x : Text => x.bytes.length) context.text
    exact Nat.le_trans (fixedAfter_result_bound c.site.text.bytes _ ";" false (by decide)) (Nat.add_le_add_right (Nat.le_of_eq length) 1)
  · change ReaderDomain c.site.ctx (run c (originalRead s)).scan.facts
    rw [t.call.finished]
    have legal := explicitDomain context t
    have merged : ReaderDomain c.site.ctx (c.applyEffects t.checked).scan.facts :=
      legal.withPath (path := (ProcedureEffects.ofMetadata c.item.effects).afterCall t.checked.scan.facts.path) legal.path
    cases id : c.id with
    | localProcedure =>
      simpa only [Invocation.finish, id] using merged
    | libraryProcedure i =>
      have all := finishedMutable t caller id
      let base : ApplicationScan := {c.applyEffects t.checked with
        reads := stateUnion t.checked.reads (c.id.hiddenReads c.site.catalog.library)
        writes := stateUnion t.checked.writes t.parsed.writes
        directCallees := (c.applyEffects t.checked).directCallees.set (i - 1) true}
      have done := foldResets (holds := fun scan => ReaderDomain c.site.ctx scan.scan.facts)
        t.parsed.writes (oneReset all t.parsed.writes) (List.range' 1 c.site.catalog.library.states.length)
        (fun j member => by
          obtain ⟨offset, bound, same⟩ := List.mem_range'.mp member
          simp only [Nat.one_mul] at same
          omega) base merged
      simpa only [Invocation.finish, id, base] using done

theorem procedure_domain {file} {s : Sources file} {site id p out layout}
    (source : ProcedureCall.Original s site id p out) (context : ProcedureCallNative.Context s site)
    (caller : CallerFrame site layout) :
    out.scan.position ≤ file.prefixBytes.length + 1 ∧ ReaderDomain site.ctx out.scan.facts := by
  cases source with
  | statement t => exact call_domain t.callTrace context caller

private theorem oneResetFlow {site : ProcedureCallNative.Site} (visible : VisibleMutable site)
    (base : ScalarMetadata.BaseReady site.ctx.scalarNames site.ctx.declarationCount)
    (env : ScalarExpression.ValidEnvironment site.text.bytes site.ctx.scalarNames) (mask : StateSet)
    (scan : ApplicationScan) (i : Nat) (positive : 0 < i) (active : i ≤ site.catalog.library.states.length)
    (ready : scan.scan.FlowReady site.ctx) : (site.resetState mask scan i).scan.FlowReady site.ctx := by
  unfold Site.resetState
  dsimp only
  split
  · rename_i written
    split
    · exact ready
    · rename_i found
      let name := (site.catalog.library.stateAt i).name
      let slot := ScalarExpression.lookup site.text.bytes site.ctx.scalarNames name.first name.after
      have live : 0 < slot := Nat.pos_of_ne_zero found
      have size : slot ≤ site.ctx.scalarNames.length := ScalarExpression.lookup_bound ..
      have mutable := visible i positive active written.2.1 written.2.2
      have declared := ScalarExpression.bodyReady_binding base.body live size mutable
      have nonempty := base.mutableNonempty slot live size mutable
      have typed := ScalarExpression.validEnvironment_declaredBoundsValid env _
        (ScalarExpression.Native.binding_mem live size)
      exact ScalarMetadata.FlowReady.replace ready slot _ live size mutable typed (declared ▸ nonempty)
        (fun _ within => within)
  · exact ready

/-- The accepted explicit arguments and the actual visible package writes
preserve all native flow clauses at the original continuation. -/
theorem call_flowReady {file} {s : Sources file} {c out layout}
    (t : CallTrace s c out) (context : ProcedureCallNative.Context s c.site)
    (caller : CallerFrame c.site layout) (env : ScalarExpression.ValidEnvironment c.site.text.bytes c.site.ctx.scalarNames)
    (ready : c.site.before.scan.FlowReady c.site.ctx) : out.scan.FlowReady c.site.ctx := by
  obtain ⟨args, _, _⟩ := checked_payload s context t.headStart t.headBound t.call
  have atOpening {start : ProcedureCallNative.Frame} (opened : ProcedureCallNative.OpeningAt c start) : start.result.scan = c.site.before.scan := by
    cases opened <;> rfl
  have initial := t.call.traversal.scan.trans (atOpening t.call.opening)
  have startReady : t.parsed.result.scan.FlowReady c.site.ctx := by rw [initial]; exact ready
  have explicit := args.checkedFlow (fun _ member => context.bounds t.call.opening member) startReady t.call.guardFold
  have merged : (c.applyEffects t.checked).scan.FlowReady c.site.ctx :=
    ScalarMetadata.FlowReady.withPath explicit ((ProcedureEffects.ofMetadata c.item.effects).afterCall t.checked.scan.facts.path)
  rw [t.semicolon]
  change (run c (originalRead s)).scan.FlowReady c.site.ctx
  rw [t.call.finished]
  cases id : c.id with
  | localProcedure => simpa only [BodyScan.FlowReady, Invocation.finish, id] using merged
  | libraryProcedure i =>
    let start : ApplicationScan := {c.applyEffects t.checked with
      reads := stateUnion t.checked.reads (c.id.hiddenReads c.site.catalog.library)
      writes := stateUnion t.checked.writes t.parsed.writes
      directCallees := (c.applyEffects t.checked).directCallees.set (i - 1) true}
    have done := foldResets (holds := fun scan => scan.scan.FlowReady c.site.ctx)
      t.parsed.writes (oneResetFlow (finishedMutable t caller id) context.base env t.parsed.writes)
      (List.range' 1 c.site.catalog.library.states.length) (fun j member => by
        obtain ⟨offset, bound, same⟩ := List.mem_range'.mp member
        simp only [Nat.one_mul] at same
        omega) start merged
    simpa only [BodyScan.FlowReady, Invocation.finish, id, start] using done

theorem procedure_flowReady {file} {s : Sources file} {site id p out layout}
    (source : ProcedureCall.Original s site id p out) (context : ProcedureCallNative.Context s site)
    (caller : CallerFrame site layout) (env : ScalarExpression.ValidEnvironment site.text.bytes site.ctx.scalarNames)
    (ready : site.before.scan.FlowReady site.ctx) : out.scan.FlowReady site.ctx := by
  cases source with
  | statement t => exact call_flowReady t.callTrace context caller env ready

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
