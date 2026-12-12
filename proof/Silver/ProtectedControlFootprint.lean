module

public import Silver.ProtectedControlMaskTrace
public import Silver.ScalarControlApplicationFootprint

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout
open ControlBlocks ExpressionFunctions ApplicationPackageSourceEffects ProcedureCallNative ProtectedObjects

set_option maxRecDepth 4096

private theorem call_reads {site : ProcedureCallNative.Site} {id payload frame prior cell}
    (used : cell ∈ ((ProcedureCall.originalStatement site payload id).footprint frame prior).reads) :
    cell ∈ site.catalog.library.effectCells (id.hiddenReads site.catalog.library) ∨ cell ∈ payload.reads frame prior := by
  cases id with
  | localProcedure => exact Or.inr used
  | libraryProcedure => exact List.mem_append.mp used

private theorem call_writes {site : ProcedureCallNative.Site} {id payload frame prior cell}
    (used : cell ∈ ((ProcedureCall.originalStatement site payload id).footprint frame prior).writes) :
    cell ∈ payload.allWrites frame (site.catalog.library.effectCells (id.hiddenWrites site.catalog.library)) := by
  cases id with
  | localProcedure => exact List.mem_append_right _ used
  | libraryProcedure => exact used

attribute [local irreducible] stateUnion Metadata.effectCells

/-- Native call masks cover explicit arguments, copybacks and hidden state
for either source caller branch. The actual formal traversal supplies every
written row; no ordinary selector is needed. -/
theorem call_coverage {file} {s : Sources file} {c : ProcedureCallNative.Invocation} {out frame prior}
    (env : FootprintFrame c.site.ctx c.site.catalog frame prior) (context : ProcedureCallNative.Context s c.site)
    (trace : CallTrace s c out) :
    MaskCoverage c.site.catalog.library (masks c.site.before)
      ((ProcedureCall.originalStatement c.site (c.payload s trace.parsed.rows) c.id).footprint frame prior)
      (masks out) := by
  let info := c.site.catalog.library
  let p := c.payload s trace.parsed.rows
  let read := writtenReads trace.entries c.site.before.reads
  let hidden := c.id.hiddenReads info
  have returned : masks out =
      ⟨stateUnion read hidden, stateUnion c.site.before.writes trace.parsed.writes, out.directCallees⟩ := by
    unfold masks
    rw [trace.effects.1, trace.effects.2]
    rfl
  rw [returned]
  have retained := original_argument_masks_preserved env.capacity trace.entries c.site.before.reads
  have inputs := call_arguments_covered env context trace
  obtain ⟨bound, same⟩ := env.physical
  have args := (checked_payload s context trace.headStart trace.headBound trace.call).1
  refine ⟨⟨fun cell member => union_left (info := info) env.capacity read hidden cell (retained cell member),
    union_left (info := info) env.capacity c.site.before.writes trace.parsed.writes⟩, ⟨?_, ?_⟩⟩
  · intro cell member
    rcases call_reads member with captured | explicit
    · exact union_right (info := info) env.capacity read hidden cell captured
    · exact union_left (info := info) env.capacity read hidden cell (inputs cell explicit)
  · intro cell member
    have used := call_writes member
    have physical : cell ∈ p.allWrites (layout bound info c.site.ctx) (info.effectCells (c.id.hiddenWrites info)) := by
      unfold ProcedureCall.Payload.allWrites
      rw [same.globalCells]
      exact used
    have role := env.role.resolve_right (trace.header.not_protectedAction trace.originBound)
    have written := (trace.call.write_cells context.library (Or.inr role) (p := p) args bound cell).mpr physical
    exact union_right (info := info) env.capacity c.site.before.writes trace.parsed.writes cell written

private theorem scalar_cells (frame : FrameLayout) (i : Nat) :
    globalCells frame [.integer i] = ReadEffects.Footprint.scalarCells frame i := by
  cases place : frame.integers i <;> simp [globalCells, FrameLayout.place, ReadEffects.Footprint.scalarCells, place]

private theorem boolean_cells (frame : FrameLayout) (i : Nat) :
    globalCells frame [.boolean i] = ReadEffects.Footprint.booleanCells frame i := by
  cases place : frame.booleans i <;> simp [globalCells, FrameLayout.place, ReadEffects.Footprint.booleanCells, place]

/-- The protected getter writes the actual bare-name scalar or Boolean
target. The native lookup guards suffice for target coverage. -/
private theorem getter_target {file site call frame prior}
    (env : FootprintFrame site.ctx.model site.catalog frame prior)
    (source : ApplicationBasic.GetterReading (file := file) site call) :
    ∀ cell ∈ globalCells frame [ScalarProcedures.targetCell (functionAssignmentTarget file.prefixBytes site.ctx.model site.before.scan)],
      cell ∈ site.catalog.library.effectCells
        (Assignments.writeReads file.prefixBytes ⟨site.ctx.model, site.catalog, none⟩ site.before.scan.position
          (ApplicationBasic.getterRhs site call)).stateReads := by
  let ctx := site.ctx.model
  let text := file.prefixBytes
  let scan := site.before.scan
  let first := skipAt text scan.position
  let after := nameAfter text first
  by_cases named : scalarTarget text ctx scan.position ≠ 0
  · let i := scalarTarget text ctx scan.position
    have kind : (ApplicationBasic.frame site).kind = .integer := ite_eq_left named
    rw [ApplicationBasic.getterRhs, kind]
    simp only [Getter.assignmentRhs]
    have bound : i ≤ ctx.scalarNames.length := ScalarExpression.lookup_bound ..
    have live : 0 < i ∧ i ≤ ctx.scalarNames.length := ⟨Nat.pos_of_ne_zero named, bound⟩
    have q := scalarLookupFrom_qualifier (text := text) (names := ctx.scalarNames)
      (count := ctx.scalarNames.length) (qualifierFirst := 0) (qualifierAfter := 0)
      (first := first) (after := after) (index := i) rfl named
    have bare : (ScalarExpression.binding ctx.scalarNames i).qualifierFirst = 0 := by
      simpa [QualifiedNames.qualifierMatches] using q
    dsimp only [ctx] at live bare
    rw [functionAssignmentTarget, ite_eq_left named]
    change ∀ cell ∈ globalCells frame [.integer i], cell ∈ site.catalog.library.effectCells _
    rw [scalar_cells]
    intro cell member
    have read := env.projection.integerSlot i cell member
    simpa only [ReadEffects.scalarRead, ite_eq_left live, bare, ne_eq, not_true_eq_false, decide_false,
      Assignments.writeReads] using read
  · have zero : scalarTarget text ctx scan.position = 0 := Classical.byContradiction named
    have flag : booleanTarget text ctx scan.position ≠ 0 := source.target.resolve_left named
    let i := booleanTarget text ctx scan.position
    have kind : (ApplicationBasic.frame site).kind = .boolean := ite_eq_right named
    rw [ApplicationBasic.getterRhs, kind]
    simp only [Getter.assignmentRhs]
    have found : BooleanBindings.lookup text ctx.booleanNames first after = i := by
      change BooleanBindings.lookup _ _ _ _ = if scalarTarget text ctx scan.position ≠ 0 then 0 else _
      rw [zero, ite_eq_right (not_not_intro rfl)]
    have bound : i ≤ ctx.booleanNames.length := found ▸ BooleanBindings.lookup_bound ..
    have live : 0 < i ∧ i ≤ ctx.booleanNames.length := ⟨Nat.pos_of_ne_zero flag, bound⟩
    have q := booleanLookupFrom_qualifier (text := text) (names := ctx.booleanNames)
      (count := ctx.booleanNames.length) (qualifierFirst := 0) (qualifierAfter := 0)
      (first := first) (after := after) (index := i) found flag
    have bare : (BooleanBindings.binding ctx.booleanNames i).qualifierFirst = 0 := by
      simpa [QualifiedNames.qualifierMatches] using q
    dsimp only [ctx] at live bare
    rw [functionAssignmentTarget, ite_eq_right (not_not_intro zero)]
    change ∀ cell ∈ globalCells frame [.boolean i], cell ∈ site.catalog.library.effectCells _
    rw [boolean_cells]
    intro cell member
    have read := env.projection.booleanSlot i cell member
    simpa only [ReadEffects.booleanRead, ite_eq_left live, bare, ne_eq, not_true_eq_false, decide_false,
      Assignments.writeReads] using read

theorem getter_coverage {file site call frame prior}
    (env : FootprintFrame site.ctx.model site.catalog frame prior)
    (source : ApplicationBasic.GetterReading (file := file) site call) :
    MaskCoverage site.catalog.library (masks site.before)
      ((ApplicationBasic.getterStatement site call).footprint frame prior) (masks (ApplicationBasic.getterResult site)) := by
  have reads := congrArg ScalarReadEffects.ReadEffect.stateReads source.readEffect
  change (ApplicationBasic.getterResult site).reads = _ at reads
  unfold masks
  rw [reads, source.writes]
  exact Masks.addEffects env.capacity _ _ _
    ⟨env.projection.complete_projection _ _, getter_target env source⟩

/-- Full source masks cover every executed semantic read and write while
retaining the exact native traversal, including both conditional arms. -/
theorem FullMaskTrace.coverage {file ctx catalog bodies lengths initial code final frame prior}
    (trace : FullMaskTrace file ctx catalog bodies lengths initial code final)
    (env : FootprintFrame ctx catalog frame prior) :
    MaskCoverage catalog.library initial (code.footprint frame prior) final := by
  induction trace with
  | empty => exact MaskCoverage.empty _ _
  | basic source _ _ tail => exact (basic_coverage env source).sequence (tail env)
  | procedure source context _ tail => exact (procedure_coverage env context source).sequence (tail env)
  | getter source _ tail => exact (getter_coverage env source).sequence (tail env)
  | @acquiring site layout id after sourceTrace _ _ source _ tail =>
    have head : MaskCoverage site.catalog.library (masks site.before)
        ((ApplicationBasic.procedureStatement site id after sourceTrace).footprint frame prior)
        (masks (ApplicationBasic.procedureResult site id after)) :=
      call_coverage env source.context sourceTrace
    exact head.sequence (tail env)
  | conditional _ _ _ _ yes no tail =>
    exact (env.guard _ _).sequence (((yes env).sequence (no env)).sequence (tail env))
  | iteration source selected _ fresh _ _ inside tail =>
    exact (loop_coverage env source selected).sequence ((inside (env.inner _ (fresh env.role))).sequence (tail env))

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
