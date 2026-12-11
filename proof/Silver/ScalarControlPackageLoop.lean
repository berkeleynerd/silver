module

public import Silver.ScalarControlOrdinaryExecution
public import Silver.ApplicationPackageLoopLayout
public import Silver.ApplicationPackageRecursiveChecking

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate Packages ApplicationPackages ApplicationPackageFrameLayout ApplicationPackageObjectRows

namespace ControlBlocks

/-- All the physical reads stay in the original context. A lexical copy
changes the local address of its fresh slot while preserving global identities. -/
theorem Composition.relayout {file ctx catalog bodies physical layout lengths before code after}
    (source : Composition file ctx catalog bodies physical lengths before code after)
    (agrees : physical.GlobalAgreement layout) :
    Composition file ctx catalog bodies layout lengths before code after := by
  induction source with
  | empty => exact .empty
  | basic head _ tail => exact .basic head tail
  | procedure head _ tail => exact .procedure (head.relayout agrees) tail
  | conditional guard incoming _ _ negative join effects _ yes no tail =>
    exact .conditional guard incoming yes no negative join effects tail
  | iteration operands checked analysis names readers entered _ exited effects _ inside tail =>
    exact .iteration operands checked analysis names readers entered inside exited effects tail

theorem Block.LocalBinders.relayout {code : Block} {physical layout : FrameLayout}
    (binders : code.LocalBinders physical) (agrees : physical.GlobalAgreement layout) : code.LocalBinders layout := by
  induction code with
  | empty => trivial
  | basic _ _ ih | procedure _ _ ih => exact ih binders
  | conditional _ _ _ _ yes no tail => exact ⟨yes binders.1, no binders.2.1, tail binders.2.2⟩
  | iteration _ i _ _ _ inside tail =>
    exact ⟨(agrees.local_iff i).mp binders.1, inside binders.2.1, tail binders.2.2⟩

end ControlBlocks

namespace ControlNative.Loop

theorem Site.packageFresh {file} {s : Site file} {scanner}
    (states : ∀ state ∈ s.catalog.library.states, state.name.first < s.before.scan.position)
    (allowed : s.allowed scanner = true) (bounded : s.before.scan.position ≤ file.prefixBytes.length + 1) :
    ∀ state ∈ s.catalog.library.states, s.binder.first ≠ state.name.first :=
  fun state member => Nat.ne_of_gt (Nat.lt_trans (states state member) (s.binder_after allowed bounded))

theorem Site.packageAgreement {file} (s : Site file) (r : Result) (bound : Nat)
    (fresh : ∀ state ∈ s.catalog.library.states, s.binder.first ≠ state.name.first) :
    (layout bound s.catalog.library (s.inner r)).GlobalAgreement (layout bound s.catalog.library s.ctx) := by
  constructor
  · intro slot
    simpa only [layout, scalarRows, Site.inner, Site.row, List.map_append, List.map_cons, List.map_nil] using
      slotAddress_append_global (bound := bound) (rows := scalarRows s.ctx)
        (stateIndex_fresh (kind := .integer) (row := ⟨s.binder.first, s.binder.after, 0, 0⟩) fresh) slot
  · intro slot
    rfl

theorem Site.packageFields {file} (s : Site file) (r : Result)
    (fields : ScalarStateFields s.catalog.library.states s.ctx.scalarNames)
    (fresh : ∀ state ∈ s.catalog.library.states, s.binder.first ≠ state.name.first) :
    ScalarStateFields s.catalog.library.states (s.inner r).scalarNames := by
  intro row member state live same
  rcases List.mem_append.mp member with prior | newRow
  · exact fields row prior state live same
  · cases List.mem_singleton.mp newRow
    exact False.elim (fresh state live same)

theorem Site.packageBinder {file} (s : Site file) (bound : Nat) :
    ∃ identity, (layout bound s.catalog.library s.ctx).integers (s.ctx.scalarNames.length + 1) = .local identity := by
  have outside : ¬ (0 < s.ctx.scalarNames.length + 1 ∧ s.ctx.scalarNames.length + 1 ≤ (scalarRows s.ctx).length) := by
    simp only [scalarRows, List.length_map]
    omega
  exact ⟨bound + 1 + (s.ctx.scalarNames.length + 1), by simp only [layout, slotAddress, outside, ite_false]⟩

/-- Widen_Into precedes the push. Every global slot reaches its declared
range, including a state that the new lexical name shadows. -/
theorem Checks.packageRange {file : OriginalFile} {s : Site file} {h r} (checked : Checks s h r)
    {bound slot identity} (fresh : ∀ state ∈ s.catalog.library.states, s.binder.first ≠ state.name.first)
    (fields : ScalarStateFields s.catalog.library.states s.ctx.scalarNames) (mode : s.ctx.elaborating = false)
    (base : ScalarMetadata.BaseReady s.ctx.scalarNames s.ctx.declarationCount)
    (count : s.before.scan.facts.count = s.ctx.scalarNames.length)
    (space : s.ctx.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit)
    (global : (layout bound s.catalog.library (s.inner r)).integers slot = .global identity) :
    ((s.inner r).flow (s.enter r).scan.facts).scalars slot = (s.inner r).analysis.declared slot := by
  have outer := (Address.globalIdentity_iff ((s.packageAgreement r bound fresh).integers slot) identity).mp global
  have live := slotAddress_global outer
  have known : slot ≤ s.ctx.scalarNames.length := by simpa only [scalarRows, List.length_map] using live.2.1
  have different : slot ≠ s.ctx.scalarNames.length + 1 := by omega
  have mutable := (scalar_global_analysis base.size base.body fields.globalRows outer).2
  rw [checked.entry_flow mode base.body count space, inner_analysis s r base.count space]
  cases h <;> simp only [Loops.Header.entry, loopEntry, arrayLoopEntry, Integer.Analysis.withIndex, Integer.put,
    different, ite_false, Integer.Analysis.widen, mutable, ite_true]

end ControlNative.Loop
end Silver.ScalarFunctions.Occurrence.Mixed
