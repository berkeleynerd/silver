module

public import Silver.ScalarControlApplicationStatementEquation
public import Silver.ScalarCallConditionalLocality
public import Silver.ApplicationPackageSourceEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout
open ControlBlocks ExpressionFunctions ApplicationPackageSourceEffects EffectSummaries
open Ordinary (OriginalBody Scope)

/-- The block is evaluated in its original package frame. A copied loop
frame may change local addresses while preserving every global identity. -/
structure FootprintFrame (ctx : ParseContext) (catalog : Visibility.Catalog) (frame : FrameLayout) (prior : Prefix) : Prop where
  role : (catalog.role = .packageRoutine ∨ catalog.role = .protectedAction)
  closed : ClosedFunctionContext ctx
  capacity : catalog.library.states.length ≤ maxStates
  stored : prior.StoredReads catalog.library
  physical : ∃ bound, (layout bound catalog.library ctx).GlobalAgreement frame

theorem FootprintFrame.inner {file} {s : Loop.Site file} {frame prior} (env : FootprintFrame s.ctx s.catalog frame prior)
    (r : Loop.Result) (fresh : ∀ state ∈ s.catalog.library.states, s.binder.first ≠ state.name.first) :
    FootprintFrame (s.inner r) s.catalog frame prior := by
  obtain ⟨bound, outer⟩ := env.physical
  have copied := s.packageAgreement r bound fresh
  exact ⟨env.role, ⟨env.closed.pure, env.closed.noArguments, env.closed.noNames, env.closed.arrayViews⟩,
    env.capacity, env.stored, bound, ⟨fun i => (copied.integers i).trans (outer.integers i),
      fun i => (copied.booleans i).trans (outer.booleans i)⟩⟩

theorem FootprintFrame.projection {ctx catalog frame prior} (env : FootprintFrame ctx catalog frame prior) :
    ProcedureCallNative.ReadProjection ⟨ctx, catalog, none⟩ frame prior.reads (ReadEffects.Covers catalog.library) := by
  obtain ⟨bound, same⟩ := env.physical
  let origin : ReadEffects.Context := ⟨ctx, catalog, none⟩
  refine ⟨ReadEffects.Covers.nil _, ReadEffects.Covers.append env.capacity, ?_, ?_, env.stored.covered (ctx := origin)⟩
  · intro slot cell member
    cases place : frame.integers slot with
    | «local» id => simp [ReadEffects.Footprint.scalarCells, place] at member
    | global id =>
      have original := (Address.globalIdentity_iff (same.integers slot) id).mpr place
      simp only [ReadEffects.Footprint.scalarCells, place, List.mem_singleton] at member
      exact member ▸ ReadEffects.scalar_frame_read origin (Or.inr env.role) env.capacity bound slot id original
  · intro slot cell member
    cases place : frame.booleans slot with
    | «local» id => simp [ReadEffects.Footprint.booleanCells, place] at member
    | global id =>
      have original := (Address.globalIdentity_iff (same.booleans slot) id).mpr place
      simp only [ReadEffects.Footprint.booleanCells, place, List.mem_singleton] at member
      exact member ▸ ReadEffects.boolean_frame_read origin (Or.inr env.role) env.capacity bound slot id original

def Masks.effects (info : Metadata) (value : Masks) : Effects :=
  maskEffects info value.reads value.writes

/-- Native masks accumulate across the complete source scan. Both the
incoming cells and the current block's effects occur in the returned masks. -/
structure MaskCoverage (info : Metadata) (initial : Masks) (effects : Effects) (final : Masks) : Prop where
  prior : Included (initial.effects info) (final.effects info)
  block : Included effects (final.effects info)

theorem MaskCoverage.empty (info : Metadata) (initial : Masks) : MaskCoverage info initial {} initial :=
  ⟨Included.refl _, ⟨fun _ member => False.elim (List.not_mem_nil member), fun _ member => False.elim (List.not_mem_nil member)⟩⟩

theorem MaskCoverage.sequence {info initial first middle second final}
    (one : MaskCoverage info initial first middle) (two : MaskCoverage info middle second final) :
    MaskCoverage info initial (first.merge second) final :=
  ⟨one.prior.trans two.prior, (one.block.trans two.prior).merge_bound two.block⟩

attribute [local irreducible] stateUnion Metadata.effectCells

theorem Masks.addEffects {info : Metadata} (capacity : info.states.length ≤ maxStates) (initial : Masks)
    (reads writes : StateSet) {effects : Effects} {callees : RoutineSet} (used : Included effects (maskEffects info reads writes)) :
    MaskCoverage info initial effects ⟨stateUnion initial.reads reads, stateUnion initial.writes writes, callees⟩ :=
  ⟨⟨union_left (info := info) capacity initial.reads reads, union_left (info := info) capacity initial.writes writes⟩,
    ⟨fun cell member => union_right (info := info) capacity initial.reads reads cell (used.reads cell member),
      fun cell member => union_right (info := info) capacity initial.writes writes cell (used.writes cell member)⟩⟩

theorem Masks.addReads {info : Metadata} (capacity : info.states.length ≤ maxStates) (initial : Masks)
    (reads : StateSet) (cells : List Cell) {callees : RoutineSet} (used : ∀ cell ∈ cells, cell ∈ info.effectCells reads) :
    MaskCoverage info initial ⟨cells, []⟩ ⟨stateUnion initial.reads reads, initial.writes, callees⟩ :=
  ⟨⟨union_left (info := info) capacity initial.reads reads, fun _ h => h⟩,
    ⟨fun cell member => union_right (info := info) capacity initial.reads reads cell (used cell member),
      fun _ member => False.elim (List.not_mem_nil member)⟩⟩

theorem FootprintFrame.guard {ctx catalog frame prior} (env : FootprintFrame ctx catalog frame prior)
    (initial : Masks) (arm : Control.Arm) :
    MaskCoverage catalog.library initial (guardFootprint arm frame prior) (initial.guard ctx catalog arm) := by
  have read := env.projection.complete_projection (.boolean arm.condition.original.value.term) arm.condition.original.value.entries
  exact Masks.addReads env.capacity initial (Control.effects ctx catalog arm.condition).stateReads
    (guardFootprint arm frame prior).reads read

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
