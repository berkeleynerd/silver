module

public import Silver.ProtectedApplicationBasicOriginal
public import Silver.ScalarControlApplicationBasicFlow
public import Silver.ScalarControlOrdinaryPhysicalEntry

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ControlNative ControlNative.Application
open ApplicationPackageFrameLayout ApplicationPackageEffects ApplicationPackageObjectRows

set_option maxRecDepth 4096

/-- These are precisely the three scalar-target guards in the protected
getter arm. They constrain the returned interval independently of its parser. -/
theorem getter_scalar_guards {f : Frame} {value : ScalarExpression.Native.FullResult}
    (scalar : f.scalar ≠ 0) (allowed : getter.rejected f value = false) :
    (ScalarExpression.binding f.ctx.scalarNames f.scalar).mutable = true ∧
      value.bounds.isEmpty = false ∧
      value.bounds.included (ScalarExpression.binding f.ctx.scalarNames f.scalar).declaredBounds = true := by
  rw [getter_rejected, ite_eq_left scalar] at allowed
  simpa only [Bool.or_eq_false_iff, Bool.not_eq_false', and_assoc] using allowed

theorem getter_domain {f : Frame} {value : ScalarExpression.Native.FullResult}
    (domain : ReaderDomain f.ctx f.input.scan.facts) (allowed : getter.rejected f value = false) :
    (assigned f value).scan.position ≤ f.text.bytes.length + 1 ∧
      ReaderDomain f.ctx (assigned f value).scan.facts := by
  refine ⟨fixedAfter_result_bound _ _ ";" false (by decide), ?_⟩
  change ReaderDomain f.ctx (if f.scalar ≠ 0 then f.input.scan.facts.replace f.scalar value.bounds else f.input.scan.facts)
  split
  · rename_i scalar
    exact domain.replace (getter_scalar_guards scalar allowed).1 _
  · exact domain

/-- All native scalar-flow clauses survive a protected getter assignment.
The Boolean branch keeps those cells; the Integer branch uses the actual
mutable, nonempty and declared-range tests before installing the result. -/
theorem getter_flowReady {f : Frame} {value : ScalarExpression.Native.FullResult}
    (env : ScalarExpression.ValidEnvironment f.text.bytes f.ctx.scalarNames)
    (ready : f.input.scan.FlowReady f.ctx) (allowed : getter.rejected f value = false) :
    (assigned f value).scan.FlowReady f.ctx := by
  change ScalarMetadata.FlowReady f.ctx.scalarNames f.ctx.declarationCount
    (if f.scalar ≠ 0 then f.input.scan.facts.replace f.scalar value.bounds else f.input.scan.facts)
  split
  · rename_i scalar
    obtain ⟨writable, nonempty, included⟩ := getter_scalar_guards scalar allowed
    have capacity : f.scalar ≤ f.ctx.scalarNames.length := ScalarExpression.lookup_bound ..
    have declared := ScalarExpression.validEnvironment_declaredBoundsValid env _
      (ScalarExpression.Native.binding_mem (Nat.pos_of_ne_zero scalar) capacity)
    have limits : (ScalarExpression.binding f.ctx.scalarNames f.scalar).declaredBounds.lower ≤ value.bounds.lower ∧
        value.bounds.upper ≤ (ScalarExpression.binding f.ctx.scalarNames f.scalar).declaredBounds.upper := by
      simpa only [Integer.Interval.included, nonempty, Bool.false_or, decide_eq_true_eq] using included
    have typed : value.bounds.Bounded := by
      have ordered : ¬ value.bounds.upper < value.bounds.lower := by
        simpa only [Integer.Interval.isEmpty, decide_eq_false_iff_not] using nonempty
      dsimp only [Integer.Interval.Bounded, Integer.InRange] at declared ⊢
      omega
    exact ScalarMetadata.FlowReady.replace ready f.scalar value.bounds
      (Nat.pos_of_ne_zero scalar) capacity writable typed nonempty
      (fun _ within => Integer.Interval.included_sound included within)
  · exact ready

/-- A getter's target is the actual bare-name lookup. It cannot replace an
unread hidden global, including when a loop binder shadows a private cell. -/
theorem getter_hidden {f : Frame} {value : ScalarExpression.Native.FullResult} {bound}
    (base : ScalarMetadata.BaseReady f.ctx.scalarNames f.ctx.declarationCount)
    (count : f.input.scan.facts.count = f.ctx.scalarNames.length)
    (decls : OrdinaryState.StateNames f.text.bytes f.catalog.library.states)
    (prior : Hidden f.text.bytes f.ctx (layout bound f.catalog.library f.ctx)
      (f.ctx.flow f.input.scan.facts)) :
    Hidden f.text.bytes f.ctx (layout bound f.catalog.library f.ctx)
      (f.ctx.flow (assigned f value).scan.facts) := by
  intro slot id global missing
  have row := OrdinaryState.global_integer_original decls global
  have other : slot ≠ f.scalar := Ne.symm (hidden_scalar_target row missing)
  change (f.ctx.flow (if f.scalar ≠ 0 then f.input.scan.facts.replace f.scalar value.bounds
    else f.input.scan.facts)).scalars slot = _
  split
  · rename_i scalar
    have capacity : f.scalar ≤ f.ctx.scalarNames.length := ScalarExpression.lookup_bound ..
    have active : f.scalar ≤ f.input.scan.facts.count := count ▸ capacity
    have low : slot ≤ ArrayBindings.scalarLimit := Nat.le_trans row.2.1 base.size
    rw [f.ctx.flow_scalar _ low, ActiveFlow.replace_model _ _ _ (Nat.pos_of_ne_zero scalar) active]
    change Integer.put f.input.scan.facts.model.scalars f.scalar (some value.bounds) slot = _
    rw [Integer.put, ite_eq_right other, ← f.ctx.flow_scalar _ low]
    exact prior slot id global missing
  · exact prior slot id global missing

noncomputable def procedureBody {file : OriginalFile} (site : BasicStatement.Site file)
    (id : ProcedureCallNative.Identity) (after : Nat) : ApplicationScan :=
  let result := (originalCalls site).procedure id after
  {result with scan := bodyToken file.prefixBytes result.scan (.symbol ";")}

/-- The full wrapper's accepted procedure trace supplies all common call
facts directly. It does not pretend that Basic_Body's selector was executed. -/
noncomputable def procedure_trace {file : OriginalFile} (site : BasicStatement.Site file) {id after start parsed entries checked}
    (permission : site.before.allowProcedureCalls = true)
    (head : ProcedureCallNative.HeadAt file.text site.ctx.model site.catalog site.locals site.before.scan.position id after)
    (first : file.first ≤ site.before.scan.position) (bound : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (source : ProcedureCallNative.CallAt ⟨site.procedure, id, after⟩ (ProcedureCallNative.originalRead site.sources)
      start parsed entries checked ((originalCalls site).procedure id after))
    (progress : site.before.scan.position < (called (originalCalls site) (frame site) id after).scan.position) :
    ProcedureCallNative.CallTrace site.sources ⟨site.procedure, id, after⟩ (procedureBody site id after) := by
  have extent := ProcedureCallNative.resolve_post bound ((ProcedureCallNative.resolve_iff bound).mpr head)
  exact ⟨start, parsed, entries, checked, permission, head,
    Nat.le_trans first (Nat.le_of_lt extent.1), extent.2.1, bound, source, rfl, progress⟩

end Silver.Packages.ProtectedObjects.ApplicationBasic
