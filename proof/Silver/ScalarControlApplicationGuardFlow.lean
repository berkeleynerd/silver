module

public import Silver.ScalarControlGuardSource
public import Silver.ScalarControlApplicationBasicFlow

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageEffects
open ApplicationPackageFrameLayout ApplicationPackageObjectRows
open Ordinary (OriginalBody Scope)

abbrev SiteAt (file : OriginalFile) (scope : Scope) (scan : ApplicationScan) : ProcedureCallNative.Site :=
  ⟨file.text, scope.ctx, scope.catalog, scope.procedures, scan⟩

theorem caller_at {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before) :
    ProcedureCallNative.CallerFrame (SiteAt file scope before) p.layout := by
  have caller := entry.caller
  change ProcedureCallNative.CallerFrame
    ⟨file.text, (p.native scope).model, scope.catalog, scope.procedures, before⟩ p.layout at caller
  rwa [entry.model] at caller

theorem package_frame {site layout} (source : ProcedureCallNative.CallerFrame site layout)
    (role : (site.catalog.role = .packageRoutine ∨ site.catalog.role = .protectedAction)) :
    ∃ bound, layout = ApplicationPackageFrameLayout.layout bound site.catalog.library site.ctx ∧
      OrdinaryState.StateNames site.text.bytes site.catalog.library.states ∧
      ScalarStateFields site.catalog.library.states site.ctx.scalarNames ∧
      Hidden site.text.bytes site.ctx layout (site.ctx.flow site.before.scan.facts) := by
  cases source with
  | main _ other _ _ | closed other => simp only [other, reduceCtorEq, or_self] at role
  | packageBody bound _ declarations fields prior | protectedAction bound _ declarations fields prior =>
      exact ⟨bound, rfl, declarations, fields, prior⟩

private theorem next_caller {site layout} (source : ProcedureCallNative.CallerFrame site layout) (next : ApplicationScan)
    (kept : (site.catalog.role = .packageRoutine ∨ site.catalog.role = .protectedAction) → Hidden site.text.bytes site.ctx layout (site.ctx.flow next.scan.facts)) :
    ProcedureCallNative.CallerFrame {site with before := next} layout := by
  cases source with
  | main first role names states => exact .main first role names states
  | closed role => exact .closed role
  | packageBody bound role declarations fields _ => exact .packageBody bound role declarations fields (kept (.inl role))
  | protectedAction bound role declarations fields _ => exact .protectedAction bound role declarations fields (kept (.inr role))

theorem entry_with_facts {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (next : ApplicationScan) (starts : file.first ≤ next.scan.position) (limit : next.scan.position ≤ file.prefixBytes.length + 1)
    (facts : ReaderDomain scope.ctx next.scan.facts)
    (kept : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction) → Hidden file.prefixBytes scope.ctx p.layout (scope.ctx.flow next.scan.facts)) :
    p.Entry scope next := by
  refine {entry with started := starts, bounded := limit, compatible := facts.cells, path := facts.path, caller := ?_}
  change ProcedureCallNative.CallerFrame
    ⟨file.text, (p.native scope).model, scope.catalog, scope.procedures, next⟩ p.layout
  rw [entry.model]
  exact next_caller (caller_at entry) next kept

def NonemptyStates (catalog : Visibility.Catalog) :=
  (catalog.role = .packageRoutine ∨ catalog.role = .protectedAction) → ∀ state ∈ catalog.library.states, state.declaredBounds.isEmpty = false

def LengthSources (text : Source) (ctx : ParseContext) (lengths : ConditionGrammar text) :=
  ∀ slot, OriginalRow ctx (.integer slot) → ¬OriginalLookup text ctx (.integer slot) → HiddenTargets slot lengths

private theorem global_bounds {ctx : ParseContext} {catalog : Visibility.Catalog} {bound slot identity}
    (states : NonemptyStates catalog) (role : (catalog.role = .packageRoutine ∨ catalog.role = .protectedAction))
    (base : ScalarMetadata.BaseReady ctx.scalarNames ctx.declarationCount)
    (fields : ScalarStateFields catalog.library.states ctx.scalarNames)
    (global : (layout bound catalog.library ctx).integers slot = .global identity) :
    ∃ bounds, ctx.analysis.declared slot = some bounds ∧ bounds.isEmpty = false := by
  have known := scalar_global_analysis base.size base.body fields.globalRows global
  have active := stateIndex_some (slotAddress_global global).2.2
  exact ⟨_, known.1, states role _ (catalog.library.stateAt_mem identity active.1 active.2.1)⟩

theorem joined_hidden {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (states : NonemptyStates scope.catalog) (role : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction)) {a b : Flow}
    (left : Hidden file.prefixBytes scope.ctx p.layout a) (right : Hidden file.prefixBytes scope.ctx p.layout b) :
    Hidden file.prefixBytes scope.ctx p.layout (a.join b) := by
  obtain ⟨bound, same, _, fields, _⟩ := package_frame (caller_at entry) role
  intro slot identity selected missing
  have physical : (layout bound scope.catalog.library scope.ctx).integers slot = .global identity := same ▸ selected
  obtain ⟨_, declared, nonempty⟩ := global_bounds states role (entry.mode ▸ entry.ready.scalars).toBaseReady fields physical
  exact (Integer.Ranges.join_fixed ((left slot identity selected missing).trans declared)
    ((right slot identity selected missing).trans declared) nonempty).trans declared.symm

theorem condition_hidden {file p scope before r} (entry : OriginalBody.Entry (file := file) p scope before)
    (states : NonemptyStates scope.catalog) (role : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction))
    (lengths : LengthSources file.prefixBytes scope.ctx (p.sources.lengths [] scope.ctx))
    (source : ((reachedSource file scope.ctx scope.catalog ⟨0, 0⟩ scope.ctx.flow (p.sources.bodies scope.catalog)
      (p.sources.lengths [] scope.ctx)).condition .allElements).At before.scan.facts before.scan.position r)
    (checked : r.Valid file scope.ctx scope.ctx.flow (p.sources.bodies scope.catalog) before.scan.position before.scan.facts)
    (truth : Bool) : Hidden file.prefixBytes scope.ctx p.layout (scope.ctx.flow (outcome r.result truth)) := by
  obtain ⟨bound, same, declarations, fields, prior⟩ := package_frame (caller_at entry) role
  intro slot identity selected missing
  have physical : (layout bound scope.catalog.library scope.ctx).integers slot = .global identity := same ▸ selected
  have row := OrdinaryState.global_integer_original declarations physical
  obtain ⟨_, declared, nonempty⟩ := global_bounds states role (entry.mode ▸ entry.ready.scalars).toBaseReady fields physical
  have excluded := reached_targets row missing (lengths slot row missing) .allElements source
  exact (excluded.preserved checked.branches.checked ((prior slot identity selected missing).trans declared)
    nonempty truth).trans declared.symm

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
