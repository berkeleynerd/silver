module

public import Silver.ScalarControlOriginalLeaves
public import Silver.PredicateBodyCorrespondence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate PackageBindings ApplicationPackages Packages BodyNative Compose

private theorem localCaller {site layout} (caller : ProcedureCallNative.CallerFrame site layout)
    (localRole : site.catalog.role ≠ .packageRoutine ∧ site.catalog.role ≠ .protectedAction) (scan : ApplicationScan) :
    ProcedureCallNative.CallerFrame {site with before := scan} layout := by
  cases caller with
  | main first role names earlier => exact .main first role names earlier
  | closed role => exact .closed role
  | packageBody _ role _ _ _ => exact False.elim (localRole.1 role)
  | protectedAction _ role _ _ _ => exact False.elim (localRole.2 role)

theorem OriginalBody.Entry.withScan {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (localRole : scope.catalog.role ≠ .packageRoutine ∧ scope.catalog.role ≠ .protectedAction) (next : ApplicationScan)
    (start : file.first ≤ next.scan.position) (bound : next.scan.position ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible scope.ctx.scalarNames scope.ctx.declarationCount next.scan.facts)
    (path : next.scan.facts.path.Bounded) : p.Entry scope next :=
  {entry with started := start, bounded := bound, compatible, path, caller := localCaller entry.caller localRole next}

theorem OriginalBody.Entry.returned {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (localRole : scope.catalog.role ≠ .packageRoutine ∧ scope.catalog.role ≠ .protectedAction) {result : ApplicationScan}
    (progress : before.scan.position ≤ result.scan.position)
    (post : BodyNative.ValidScan file.prefixBytes (p.native scope) result.scan) : p.Entry scope result := by
  refine entry.withScan localRole result (Nat.le_trans entry.started progress) post.1 ?_ post.2.2.1
  have compat := post.2.2.2.compatible
  change ScalarMetadata.OverlayCompatible (p.native scope).model.scalarNames
    (p.native scope).model.declarationCount result.scan.facts at compat
  simpa only [entry.model] using compat

theorem OriginalBody.Entry.token {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (localRole : scope.catalog.role ≠ .packageRoutine ∧ scope.catalog.role ≠ .protectedAction) {keyword : String} (nonempty : keyword.toList ≠ [])
    (present : fixedAfter scope.text before.scan.position keyword true ≠ 0) :
    p.Entry scope (Ordinary.token scope.text before (.word keyword)) := by
  rw [entry.text] at present ⊢
  obtain ⟨start, bound, _⟩ := Guard.keyword_domain keyword nonempty entry.started entry.bounded present
  exact entry.withScan localRole _ start bound entry.compatible entry.path

def OriginalBody.Effects {file} (p : OriginalBody file) (scope : Scope) (scan : ApplicationScan) (a : Arm) : Prop :=
  a.Original file scope (p.sources.bodies scope.catalog) ∧ p.Entry scope a.positive ∧
    (scan.scan.position ≤ a.yes.scan.position →
      a.yes.scan.position ≤ file.prefixBytes.length + 1 → p.Entry scope a.negative)

theorem OriginalBody.Entry.guard {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (localRole : scope.catalog.role ≠ .packageRoutine ∧ scope.catalog.role ≠ .protectedAction) (recursive : Calls) {keyword : String}
    (nonempty : keyword.toList ≠ []) (found : fixedAfter scope.text before.scan.position keyword true ≠ 0)
    (opening : before.scan.position < (arm (p.link recursive) scope before keyword).positive.scan.position) :
    p.Effects scope before (arm (p.link recursive) scope before keyword) := by
  let a := arm (p.link recursive) scope before keyword
  let g := (reachedSource file scope.ctx scope.catalog ⟨0, 0⟩ scope.ctx.flow
    (p.sources.bodies scope.catalog) (p.sources.lengths [] scope.ctx)).condition .allElements
  have tried : p.Entry scope a.tested := entry.token localRole nonempty found
  have linked : a.condition = Guard.projected scope.ctx scope.catalog g a.tested := Guard.native_projection ..
  have isThen : a.positive = Guard.branch file.prefixBytes a.tested a.condition := by rw [← entry.text]; rfl
  have entered : (Guard.branch file.prefixBytes a.tested a.condition).scan.position ≠ 0 :=
    isThen ▸ Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) opening)
  obtain ⟨guard, source, yes, result, _⟩ := Guard.branch_original linked
    (entry.readers.readers.condition .allElements) tried.started tried.bounded tried.compatible tried.path entered
  have y : a.positive.scan.facts = guard.condition.whenTrue := by
    exact (congrArg ConditionResult.whenTrue result).symm
  have n : a.negative.scan.facts = guard.condition.whenFalse :=
    (congrArg ConditionResult.whenFalse result).symm
  have limit : a.positive.scan.position ≤ file.prefixBytes.length + 1 := by
    rw [isThen]
    exact fixedAfter_result_bound _ _ "then" true (by decide)
  refine ⟨⟨guard, source, yes.trans isThen.symm, n⟩,
    entry.withScan localRole _ (Nat.le_trans entry.started (Nat.le_of_lt opening)) limit
      (y ▸ source.reading.branches.compatible true) (y ▸ source.reading.branches.bounded true), ?_⟩
  intro progress bound
  exact entry.withScan localRole _ (Nat.le_trans entry.started progress) bound
    (n ▸ source.reading.branches.compatible false) (n ▸ source.reading.branches.bounded false)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
