module

public import Silver.ScalarControlApplicationFootprintFrame

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout
open ControlBlocks ExpressionFunctions ApplicationPackageSourceEffects

theorem loop_coverage {file} {s : Loop.Site file} {r header frame prior}
    (env : FootprintFrame s.ctx s.catalog frame prior)
    (source : Loop.Checks s header r) (selected : Loop.Selected s header r) :
    MaskCoverage s.catalog.library (masks s.before) ⟨header.reads frame prior, []⟩ (masks (s.enter r)) := by
  have entered : masks (s.enter r) =
      ⟨Loop.reads s header, s.before.writes, (Loop.readEffect s header).directCallees⟩ := congrArg masks source.input
  rw [entered]
  cases selected with
  | array _ allowed => simp [loopArrayAllowed, env.closed.pure] at allowed
  | range => exact MaskCoverage.empty _ _
  | @counted operands _ _ _ =>
    let bits := fun (v : CheckedInteger) => (ReadEffects.complete ⟨s.ctx, s.catalog, none⟩
      (.integer v.original.value.term) v.original.value.entries).stateReads
    have read (v : CheckedInteger) : ∀ cell ∈ Loops.boundReads v frame prior, cell ∈ s.catalog.library.effectCells (bits v) :=
      env.projection.complete_projection (.integer v.original.value.term) v.original.value.entries
    simp only [Loop.reads, Loop.readEffect, Counted.Reading.header, ScalarReadEffects.unionReads,
      ApplicationScan.readEffect]
    apply Masks.addReads env.capacity (masks s.before) (stateUnion (bits operands.lower) (bits operands.upper))
      (Loops.boundReads operands.lower frame prior ++ Loops.boundReads operands.upper frame prior)
    intro cell member
    rcases List.mem_append.mp member with lower | upper
    · exact union_left env.capacity _ _ cell (read _ _ lower)
    · exact union_right env.capacity _ _ cell (read _ _ upper)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
