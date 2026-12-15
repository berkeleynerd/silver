module

public import Silver.ScalarProcedureCallNativeFootprints
public import Silver.ScalarCallProcedureLocality
public import Silver.ScalarExpressionFunctionPackageEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings Packages ScalarReadEffects ProcedureCall ExpressionFunctions
open ApplicationPackageFrameLayout

/-- Index the existing footprint traversal by caller slot. Closed callees do
not read a caller's local slots. Their package reads use the separate global
footprint of the same argument. -/
def callerSlots : FrameLayout := ⟨Address.global, Address.global⟩

def directReads : Argument → List Cell
  | .expression _ a => ReadEffects.Footprint.complete callerSlots (fun _ => []) a.value.term a.value.nested
  | .inputOutput t => [ScalarProcedures.targetCell t]

private def Bare (s : Site) : Cell → Prop
  | .integer i => (0 < i ∧ i ≤ s.ctx.scalarNames.length) ∧ (ScalarExpression.binding s.ctx.scalarNames i).qualifierFirst = 0
  | .boolean i => (0 < i ∧ i ≤ s.ctx.booleanNames.length) ∧ (BooleanBindings.binding s.ctx.booleanNames i).qualifierFirst = 0

private theorem watch_integer (s : Site) (i : Nat) (valid : Bare s (.integer i)) :
    (ReadEffects.scalarRead ⟨s.ctx, s.catalog, cellWatch s.ctx (.integer i)⟩ i).watchedObject = true := by
  obtain ⟨inside, bare⟩ := valid
  cases role : s.catalog.role <;>
    simp [ReadEffects.scalarRead, ReadEffects.bindingRead, role, inside, bare, objectRead, cellWatch]

private theorem watch_boolean (s : Site) (i : Nat) (valid : Bare s (.boolean i)) :
    (ReadEffects.booleanRead ⟨s.ctx, s.catalog, cellWatch s.ctx (.boolean i)⟩ i).watchedObject = true := by
  obtain ⟨inside, bare⟩ := valid
  cases role : s.catalog.role <;>
    simp [ReadEffects.booleanRead, ReadEffects.bindingRead, role, inside, bare, objectRead, cellWatch]

private theorem watch_projection (s : Site) (cell : Cell) (bare : Bare s cell) :
    ReadProjection ⟨s.ctx, s.catalog, cellWatch s.ctx cell⟩ callerSlots (fun _ => [])
      (fun cells effect => cell ∈ cells → effect.watchedObject = true) := by
  constructor
  · simp
  · intro _ _ a b left right member
    rcases List.mem_append.mp member with hit | hit
    · simp [unionReads, left hit]
    · simp [unionReads, right hit]
  · intro i member
    have same : cell = .integer i := List.mem_singleton.mp member
    subst cell
    exact watch_integer s i bare
  · intro i member
    have same : cell = .boolean i := List.mem_singleton.mp member
    subst cell
    exact watch_boolean s i bare
  · simp

theorem sibling_direct_reads {file} {s : Sources file} {c : Invocation} {rows : Nat → Actual} {i j t arg}
    (different : i ≠ j) (member : j ∈ c.slots) (guards : SlotGuards c.site (originalRead s) c.id c.after c.slots rows i)
    (left : SlotAt s c.site (c.parameter i) (rows i)) (right : SlotAt s c.site (c.parameter j) (rows j))
    (typed : c.site.catalog.library.Typed) (target : slotOutput c.site (c.parameter i) (rows i) = some t)
    (input : slotInput s c.site (c.parameter j) (rows j) = some arg) :
    ScalarProcedures.targetCell t ∉ directReads arg := by
  cases arg with
  | inputOutput u =>
    exact fun member => sibling_targets different ‹j ∈ c.slots› guards left right target
      (SlotAt.copy input).2 (List.mem_singleton.mp member)
  | expression first a =>
    have absent := sibling_expression different member guards left right typed target input
    obtain ⟨writable, rfl⟩ := left.output target
    have bare := writable.bare_cell
    have rule := watch_projection c.site _ bare
    exact fun hit => Bool.noConfusion ((rule.complete_projection a.value.term a.value.nested hit).symm.trans absent)

private theorem active_slot {info : Metadata} {i : Nat} (positive : 0 < i) (active : i ≤ info.states.length) :
    i ∈ List.range' 1 info.states.length :=
  List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩

theorem hidden_target {file} {s : Sources file} {c : Invocation} {rows : Nat → Actual} {i t}
    (enabled : c.site.catalog.role = .main ∨ c.site.catalog.role = .packageRoutine)
    (guards : SlotGuards c.site (originalRead s) c.id c.after c.slots rows i)
    (physical : SlotAt s c.site (c.parameter i) (rows i)) (output : slotOutput c.site (c.parameter i) (rows i) = some t)
    (bound : Nat) {cell} (global : (layout bound c.site.catalog.library c.site.ctx).place (ScalarProcedures.targetCell t) = .global cell) :
    cell ∉ c.site.catalog.library.effectCells (c.id.hiddenReads c.site.catalog.library) ∧
    cell ∉ c.site.catalog.library.effectCells (c.id.hiddenWrites c.site.catalog.library) := by
  obtain ⟨w, rfl⟩ := physical.output output
  obtain ⟨state, positive, active, rfl⟩ := layout_global_state global
  have found := (w.state_cell enabled bound positive).mpr global
  have clear := (guards.writable w.present).1 (found ▸ Nat.ne_of_gt positive)
  rw [found] at clear
  simp only [Metadata.effectCells_index positive active, clear.1, clear.2, Bool.false_eq_true, not_false_eq_true, and_self]

theorem main_read_projection (c : Site) (prior : Prefix) (stored : prior.StoredReads c.catalog.library)
    (capacity : c.catalog.library.states.length ≤ maxStates) :
    ReadProjection ⟨c.ctx, c.catalog, none⟩ Initializers.localLayout prior.reads
      (ReadEffects.Covers c.catalog.library) where
  empty := ReadEffects.Covers.nil _
  union := ReadEffects.Covers.append capacity
  integerSlot _ := ReadEffects.Covers.nil _ _
  booleanSlot _ := ReadEffects.Covers.nil _ _
  callee := stored.covered (ctx := ⟨c.ctx, c.catalog, none⟩)

theorem hidden_expression {file} {s : Sources file} {c : Invocation} {rows : Nat → Actual} {i first a}
    (guards : SlotGuards c.site (originalRead s) c.id c.after c.slots rows i)
    (row : SlotAt s c.site (c.parameter i) (rows i))
    (input : slotInput s c.site (c.parameter i) (rows i) = some (.expression first a))
    {cells : List Cell} (covered : ReadEffects.Covers c.site.catalog.library cells
      (ReadEffects.complete ⟨c.site.ctx, c.site.catalog, none⟩ a.value.term a.value.nested)) :
    ∀ cell ∈ cells, cell ∉ c.site.catalog.library.effectCells (c.id.hiddenWrites c.site.catalog.library) := by
  intro cell read forbidden
  obtain ⟨offset, live, written, rfl⟩ := (c.site.catalog.library.mem_effectCells _ _).mp forbidden
  have bit := (c.site.catalog.library.effectCells_index (by omega : 0 < offset + 1)
    (by omega : offset + 1 ≤ c.site.catalog.library.states.length)).mp (covered _ read)
  have mask := (row.expression input).2.2.2.2
  rw [← mask] at bit
  have disjoint := guards.conflicts (offset + 1) (active_slot (by omega) (by omega)) written
  exact Bool.noConfusion (bit.symm.trans disjoint)

theorem copy_reads_place (frame : FrameLayout) (prior : Prefix) (t : Target) (cell : Cell) :
    cell ∈ (Argument.inputOutput t).footprint frame prior ↔ frame.place (ScalarProcedures.targetCell t) = .global cell := by
  cases t with
  | integer i bounds => cases located : frame.integers i <;>
      simp [Argument.footprint, Argument.operand, ReadExpression.atom, ExpressionActual.ofExisting, ScalarProcedures.targetRead,
        ReadEffects.Footprint.complete, ReadEffects.Footprint.actual, ReadEffects.Footprint.integer,
        ReadEffects.Footprint.integerExisting, ReadEffects.Footprint.scalarCells, ReadEffects.Footprint.collect,
        FrameLayout.place, ScalarProcedures.targetCell, located, eq_comm]
  | boolean i => cases located : frame.booleans i <;>
      simp [Argument.footprint, Argument.operand, ReadExpression.atom, ExpressionActual.ofExisting, ScalarProcedures.targetRead,
        ReadEffects.Footprint.complete, ReadEffects.Footprint.actual, ReadEffects.Footprint.boolean,
        ReadEffects.Footprint.conditionExisting, ReadEffects.Footprint.booleanCells, ReadEffects.Footprint.collect,
        FrameLayout.place, ScalarProcedures.targetCell, located, eq_comm]

theorem sibling_global {file} {s : Sources file} {c : Invocation} {rows : Nat → Actual} {i j target arg}
    (enabled : c.site.catalog.role = .main ∨ c.site.catalog.role = .packageRoutine)
    (different : i ≠ j) (member : j ∈ c.slots) (guards : SlotGuards c.site (originalRead s) c.id c.after c.slots rows i)
    (left : SlotAt s c.site (c.parameter i) (rows i)) (right : SlotAt s c.site (c.parameter j) (rows j))
    (output : slotOutput c.site (c.parameter i) (rows i) = some target)
    (input : slotInput s c.site (c.parameter j) (rows j) = some arg)
    (bound : Nat) {cell} (global : (layout bound c.site.catalog.library c.site.ctx).place (ScalarProcedures.targetCell target) = .global cell)
    (prior : Prefix) (stored : prior.StoredReads c.site.catalog.library) (capacity : c.site.catalog.library.states.length ≤ maxStates) :
    cell ∉ arg.footprint (layout bound c.site.catalog.library c.site.ctx) prior := by
  obtain ⟨w, rfl⟩ := left.output output
  obtain ⟨state, positive, active, rfl⟩ := layout_global_state global
  have found := (w.state_cell enabled bound positive).mpr global
  have stateId : privateStateOf c.site.catalog.library (rows i).object = state := by
    rw [w.state, Site.privateId, ite_eq_left enabled] at found
    exact found
  have apart := (sibling_guards ..).mp ((guards.writable w.present).2 j member different)
  cases arg with
  | inputOutput t =>
    obtain ⟨other, rfl⟩ := right.output (SlotAt.copy input).2
    rw [ite_eq_left other.present] at apart
    intro read
    have placed := (copy_reads_place _ prior _ _).mp read
    have index := (other.state_cell enabled bound positive).mpr placed
    rw [other.state, Site.privateId, ite_eq_left enabled] at index
    exact apart ((privateStateOf_same (stateId ▸ Nat.ne_of_gt positive)).mp (stateId.trans index.symm))
  | expression first a =>
    obtain ⟨_, _, _, absent, mask⟩ := right.expression input
    simp only [absent, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, found] at apart
    rw [ite_eq_left (Nat.ne_of_gt positive)] at apart
    let ctx : ReadEffects.Context := ⟨c.site.ctx, c.site.catalog, none⟩
    have covered := ReadEffects.complete_covered ctx
      (enabled.elim Or.inl (fun routine => Or.inr (Or.inl routine))) capacity bound prior.reads
      (stored.covered (ctx := ctx)) a.value.term a.value.nested
    intro read
    have bit := (c.site.catalog.library.effectCells_index positive active).mp (covered _ read)
    rw [← mask] at bit
    exact Bool.noConfusion (bit.symm.trans apart)

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
