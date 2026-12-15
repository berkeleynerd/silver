module

public import Silver.ScalarControlApplicationArgumentFootprint

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout
open ControlBlocks ExpressionFunctions ApplicationPackageSourceEffects ProcedureCallNative

private theorem original_reads {site : ProcedureCallNative.Site} {id payload frame prior cell}
    (used : cell ∈ ((ProcedureCall.originalStatement site payload id).footprint frame prior).reads) :
    cell ∈ site.catalog.library.effectCells (id.hiddenReads site.catalog.library) ∨ cell ∈ payload.reads frame prior := by
  cases id with
  | localProcedure => exact Or.inr used
  | libraryProcedure => exact List.mem_append.mp used

private theorem original_writes {site : ProcedureCallNative.Site} {id payload frame prior cell}
    (used : cell ∈ ((ProcedureCall.originalStatement site payload id).footprint frame prior).writes) :
    cell ∈ payload.allWrites frame (site.catalog.library.effectCells (id.hiddenWrites site.catalog.library)) := by
  cases id with
  | localProcedure => exact List.mem_append_right _ used
  | libraryProcedure => exact used

attribute [local irreducible] stateUnion Metadata.effectCells

theorem procedure_coverage {file} {s : Sources file} {site id payload out frame prior}
    (env : FootprintFrame site.ctx site.catalog frame prior) (context : ProcedureCallNative.Context s site)
    (source : ProcedureCall.Original s site id payload out) :
    MaskCoverage site.catalog.library (masks site.before) ((ProcedureCall.originalStatement site payload id).footprint frame prior)
      (masks out) := by
  cases source with
  | @statement c _ trace =>
    let info := c.site.catalog.library
    let p := c.payload s trace.parsed.rows
    let read := writtenReads trace.entries c.site.before.reads
    let hidden := c.id.hiddenReads info
    have reads : out.reads = stateUnion read hidden := trace.effects.1
    have writes : out.writes = stateUnion c.site.before.writes trace.parsed.writes := trace.effects.2
    have returned : masks out =
        ⟨stateUnion read hidden, stateUnion c.site.before.writes trace.parsed.writes, out.directCallees⟩ := by
      unfold masks
      rw [reads, writes]
    rw [returned]
    have retained := original_argument_masks_preserved env.capacity trace.entries c.site.before.reads
    have inputs := original_arguments_covered env context trace
    obtain ⟨bound, same⟩ := env.physical
    have args := (checked_payload s context trace.headStart trace.headBound trace.call).1
    refine ⟨⟨fun cell member => union_left (info := info) env.capacity read hidden cell (retained cell member),
      union_left (info := info) env.capacity c.site.before.writes trace.parsed.writes⟩, ⟨?_, ?_⟩⟩
    · intro cell member
      rcases original_reads member with captured | explicit
      · exact union_right (info := info) env.capacity read hidden cell captured
      · exact union_left (info := info) env.capacity read hidden cell (inputs cell explicit)
    · intro cell member
      have used := original_writes member
      have physical : cell ∈ p.allWrites (layout bound info c.site.ctx) (info.effectCells (c.id.hiddenWrites info)) := by
        unfold ProcedureCall.Payload.allWrites
        rw [same.globalCells]
        exact used
      have role := env.role.resolve_right (trace.header.not_protectedAction trace.originBound)
      have written := (trace.call.write_cells context.library (Or.inr role) (p := p) args bound cell).mpr physical
      exact union_right (info := info) env.capacity c.site.before.writes trace.parsed.writes cell written

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
