module

public import Silver.ScalarControlApplicationFootprintFrame
public import Silver.ScalarProcedureCallNativeTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout
open ControlBlocks ExpressionFunctions ApplicationPackageSourceEffects ProcedureCallNative

private theorem copy_reads {file} {s : Sources file} {site f row t frame prior}
    (env : FootprintFrame site.ctx site.catalog frame prior) (role : site.catalog.role = .packageRoutine)
    (physical : SlotAt s site f row)
    (input : slotInput s site f row = some (.inputOutput t)) (cell : Cell)
    (used : cell ∈ (ProcedureCall.Argument.inputOutput t).footprint frame prior) :
    cell ∈ site.catalog.library.effectCells row.reads := by
  obtain ⟨mode, output⟩ := SlotAt.copy input
  obtain ⟨writable, target⟩ := physical.output output
  obtain ⟨bound, agrees⟩ := env.physical
  let slot := ScalarProcedures.targetCell t
  have placed := (copy_reads_place frame prior t cell).mp used
  have recovered : cell ∈ globalCells (layout bound site.catalog.library site.ctx) [slot] := by
    rw [agrees.globalCells]
    exact globalCells_mem.mpr ⟨slot, List.mem_cons_self, placed⟩
  obtain ⟨selected, singleton, atSlot⟩ := globalCells_mem.mp recovered
  rw [List.mem_singleton.mp singleton] at atSlot
  obtain ⟨state, positive, active, rfl⟩ := layout_global_state atSlot
  have stateEq : row.state = state := (writable.state_cell (Or.inr role) bound positive).mpr (target ▸ atSlot)
  have noninput : f.mode ≠ .input := by rw [mode]; decide
  have physicalRow := physical.physical.trans (writable_row noninput (physical.physical ▸ physical.present)).2.2
  have readMask : row.reads = ownReads row.state f.mode :=
    (congrArg Actual.reads physicalRow).trans (congrArg (fun n => ownReads n f.mode) (congrArg Actual.state physicalRow).symm)
  apply (Metadata.effectCells_index positive active).mpr
  rw [readMask, stateEq, mode, ownReads, ite_eq_left ⟨Nat.ne_of_gt positive, rfl⟩]
  have within := Nat.le_trans active env.capacity
  have fits : state - 1 < emptyStateSet.length := by simpa only [emptyStateSet, List.length_replicate] using (show state - 1 < maxStates by omega)
  simp only [StateSet.get, List.getD_eq_getElem?_getD, List.getElem?_set_self fits, Option.getD_some]

private theorem argument_reads {file} {s : Sources file} {site f row arg frame prior}
    (env : FootprintFrame site.ctx site.catalog frame prior) (role : site.catalog.role = .packageRoutine)
    (physical : SlotAt s site f row)
    (input : slotInput s site f row = some arg) :
    ∀ cell ∈ arg.footprint frame prior, cell ∈ site.catalog.library.effectCells row.reads := by
  cases arg with
  | inputOutput t => exact copy_reads env role physical input
  | expression first a =>
    have eqn := (physical.expression input).2.2.2.2
    rw [eqn]
    exact env.projection.complete_projection a.value.term a.value.nested

def writtenReads (entries : List Written) (before : StateSet) : StateSet :=
  entries.foldl (fun old r => stateUnion old r.actual.reads) before

attribute [local irreducible] stateUnion Metadata.effectCells

private theorem read_fold {info : Metadata} (cap : info.states.length ≤ maxStates) (entries : List Written)
    (before : StateSet) (cell : Cell)
    (used : cell ∈ info.effectCells before ∨ ∃ r ∈ entries, cell ∈ info.effectCells r.actual.reads) :
    cell ∈ info.effectCells (writtenReads entries before) := by
  induction entries generalizing before with
  | nil =>
    rcases used with h | ⟨_, no, _⟩
    · exact h
    · contradiction
  | cons first rest ih =>
    apply ih (stateUnion before first.actual.reads)
    rcases used with old | ⟨r, member, read⟩
    · exact Or.inl (union_left (info := info) cap before first.actual.reads cell old)
    · rcases List.mem_cons.mp member with rfl | later
      · exact Or.inl (union_right (info := info) cap before r.actual.reads cell read)
      · exact Or.inr ⟨r, later, read⟩

theorem call_arguments_covered {file} {s : Sources file} {c : ProcedureCallNative.Invocation} {out frame prior}
    (env : FootprintFrame c.site.ctx c.site.catalog frame prior) (context : ProcedureCallNative.Context s c.site) (trace : CallTrace s c out) :
    ∀ cell ∈ (c.payload s trace.parsed.rows).reads frame prior,
      cell ∈ c.site.catalog.library.effectCells (writtenReads trace.entries c.site.before.reads) := by
  intro cell member
  obtain ⟨cells, mapped, contained⟩ := List.mem_flatten.mp member
  obtain ⟨arg, found, rfl⟩ := List.mem_map.mp mapped
  obtain ⟨i, present, parsed⟩ := List.mem_filterMap.mp found
  have physical := trace.call.original_slots s context trace.headStart trace.headBound i present
  have role := env.role.resolve_right (trace.header.not_protectedAction trace.originBound)
  have read := argument_reads env role physical parsed cell contained
  obtain ⟨r, written, _, installed, _⟩ := trace.call.formals present
  exact read_fold env.capacity trace.entries c.site.before.reads cell (Or.inr ⟨r, written, installed ▸ read⟩)

theorem original_arguments_covered {file} {s : Sources file} {c : ProcedureCallNative.Invocation} {out frame prior}
    (env : FootprintFrame c.site.ctx c.site.catalog frame prior) (context : ProcedureCallNative.Context s c.site) (trace : Trace s c out) :
    ∀ cell ∈ (c.payload s trace.parsed.rows).reads frame prior,
      cell ∈ c.site.catalog.library.effectCells (writtenReads trace.entries c.site.before.reads) :=
  call_arguments_covered env context trace.callTrace

theorem original_argument_masks_preserved {info : Metadata} (capacity : info.states.length ≤ maxStates)
    (entries : List Written) (initial : StateSet) :
    ∀ cell ∈ info.effectCells initial, cell ∈ info.effectCells (writtenReads entries initial) :=
  fun cell used => read_fold capacity entries initial cell (Or.inl used)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
