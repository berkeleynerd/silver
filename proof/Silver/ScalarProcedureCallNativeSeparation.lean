module

public import Silver.ScalarProcedureCallNativeAliasReads

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Predicate PackageBindings Packages ProcedureCall ExpressionFunctions ApplicationPackageFrameLayout

inductive Placement (c : Site) : FrameLayout → Prop
  | localRows : Placement c Initializers.localLayout
  | packageRows (bound : Nat) : c.catalog.role = .packageRoutine → Placement c (layout bound c.catalog.library c.ctx)

private theorem local_place {cell global : Cell} : Initializers.localLayout.place cell ≠ .global global := by
  cases cell <;> intro impossible <;> cases impossible

private theorem Placement.covered {c : Site} {frame : FrameLayout} (placed : Placement c frame)
    (capacity : c.catalog.library.states.length ≤ maxStates) (prior : Prefix) (stored : prior.StoredReads c.catalog.library)
    (a : ParsedInput ReadExpression) (first : Nat) : ReadEffects.Covers c.catalog.library
      ((Argument.expression first a).footprint frame prior) (ReadEffects.complete ⟨c.ctx, c.catalog, none⟩ a.value.term a.value.nested) := by
  cases placed with
  | localRows => exact (main_read_projection c prior stored capacity).complete_projection a.value.term a.value.nested
  | packageRows bound role =>
    let ctx : ReadEffects.Context := ⟨c.ctx, c.catalog, none⟩
    exact ReadEffects.complete_covered ctx (Or.inr (Or.inl role)) capacity bound prior.reads
      (stored.covered (ctx := ctx)) a.value.term a.value.nested

/-- Argument separation is indexed by the selected formal, so the same in-out
slot can supply its own input. All other writable or read siblings are tested,
including their package callees' transitive reads. -/
structure Apart {file} (s : Sources file) (c : Invocation) (rows : Nat → Actual) (frame : FrameLayout) (prior : Prefix) : Prop where
  targets : ∀ i ∈ c.slots, ∀ j ∈ c.slots, i ≠ j → ∀ t u, slotOutput c.site (c.parameter i) (rows i) = some t →
    slotOutput c.site (c.parameter j) (rows j) = some u → ScalarProcedures.targetCell t ≠ ScalarProcedures.targetCell u
  direct : ∀ i ∈ c.slots, ∀ j ∈ c.slots, i ≠ j → ∀ t a, slotOutput c.site (c.parameter i) (rows i) = some t →
    slotInput s c.site (c.parameter j) (rows j) = some a → ScalarProcedures.targetCell t ∉ directReads a
  globals : ∀ i ∈ c.slots, ∀ j ∈ c.slots, i ≠ j → ∀ t a, slotOutput c.site (c.parameter i) (rows i) = some t →
    slotInput s c.site (c.parameter j) (rows j) = some a → ∀ cell,
    frame.place (ScalarProcedures.targetCell t) = .global cell → cell ∉ a.footprint frame prior
  hiddenTargets : ∀ t ∈ (c.payload s rows).outputs, ∀ cell, frame.place (ScalarProcedures.targetCell t) = .global cell →
    cell ∉ c.site.catalog.library.effectCells (c.id.hiddenReads c.site.catalog.library) ∧
    cell ∉ c.site.catalog.library.effectCells (c.id.hiddenWrites c.site.catalog.library)
  hiddenInputs : ∀ a ∈ (c.payload s rows).inputs, ∀ cell ∈ a.footprint frame prior,
    cell ∉ c.site.catalog.library.effectCells (c.id.hiddenWrites c.site.catalog.library)

theorem CallAt.apart {file} (s : Sources file) {c : Invocation} (context : Context s c.site)
    (started : file.first ≤ c.after) (bounded : c.after ≤ file.prefixBytes.length + 1)
    {start parsed entries final result} (source : CallAt c (originalRead s) start parsed entries final result)
    {frame} (placed : Placement c.site frame) (prior : Prefix) (stored : prior.StoredReads c.site.catalog.library) :
    Apart s c parsed.rows frame prior := by
  have rows := source.original_slots s context started bounded
  have guards := checkRows_guards source.guardFold
  have capacity := context.library.2.2.2.2.1
  have noHidden {i t cell} (member : i ∈ c.slots) (out : slotOutput c.site (c.parameter i) (parsed.rows i) = some t)
      (address : frame.place (ScalarProcedures.targetCell t) = .global cell) :
      cell ∉ c.site.catalog.library.effectCells (c.id.hiddenReads c.site.catalog.library) ∧
      cell ∉ c.site.catalog.library.effectCells (c.id.hiddenWrites c.site.catalog.library) := by
    cases placed with
    | localRows => exact False.elim (local_place address)
    | packageRows bound role => exact hidden_target (Or.inr role) (guards i member) (rows i member) out bound address
  constructor
  · intro i hi j hj different t u out other
    exact sibling_targets different hj (guards i hi) (rows i hi) (rows j hj) out other
  · intro i hi j hj different t a out input
    exact sibling_direct_reads different hj (guards i hi) (rows i hi) (rows j hj) context.library out input
  · intro i hi j hj different t a out input cell address
    cases placed with
    | localRows => exact False.elim (local_place address)
    | packageRows bound role =>
      exact sibling_global (Or.inr role) different hj (guards i hi) (rows i hi) (rows j hj)
        out input bound address prior stored capacity
  · intro target member cell address
    obtain ⟨i, hi, out⟩ := List.mem_filterMap.mp member
    exact noHidden hi out address
  · intro arg member cell read
    obtain ⟨i, hi, input⟩ := List.mem_filterMap.mp member
    cases arg with
    | inputOutput target =>
      exact (noHidden hi (SlotAt.copy input).2 ((copy_reads_place frame prior target cell).mp read)).2
    | expression first a =>
      exact hidden_expression (guards i hi) (rows i hi) input (placed.covered capacity prior stored a first) cell read

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
