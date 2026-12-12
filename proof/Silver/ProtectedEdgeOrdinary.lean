module

public import Silver.ProtectedEdgeTrace
public import Silver.ProtectedOrdinaryInventory
public import Silver.ProtectedOrdinaryRoutineMetadata

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Locking
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody

set_option maxRecDepth 4096

variable {info : Metadata} {caller : Caller}

/-- Unfold the recorded output fold, exposing every row's own operand
independently of whether another output calls the same getter. -/
private theorem output_edges (catalog : Visibility.Catalog) (rows : List OutputPrefix.Row) (seen : RoutineSet)
    (edges : MaskEdges info caller (outputPrefixCallees seen rows)) :
    MaskEdges info caller seen ∧ ∀ row ∈ rows, ExpressionEdges info caller row.input.value := by
  induction rows generalizing seen with
  | nil => exact ⟨edges, by simp⟩
  | cons head rest ih =>
    obtain ⟨prior, later⟩ := ih (unionCallees seen
      (ReadEffects.directCallees head.input.value.term head.input.value.nested)) edges
    let ctx : ReadEffects.Context := ⟨procedurePrefixContext head.frame 0, catalog, none⟩
    have here : MaskEdges info caller
        (ReadEffects.complete ctx head.input.value.term head.input.value.nested).directCallees := by
      rw [ReadEffects.complete_callees]
      exact prior.right
    exact ⟨prior.left, List.forall_mem_cons.mpr ⟨MaskEdges.expression here, later⟩⟩

private theorem return_edges {calls text h ctx scan out}
    (read : Completion.checkedReturn calls text h ctx scan = some out)
    (edges : MaskEdges info caller out.directCallees) : MaskEdges info caller scan.directCallees := by
  dsimp only [Completion.checkedReturn] at read
  split at read
  · contradiction
  · split at read
    · split at read
      · contradiction
      · cases read
        exact edges.left
    · cases read
      exact edges

/-- Every installation selected by the ordinary scanner transfers its
original prefix and complete statement tree into its installed row. -/
theorem installation_edges {file : OriginalFile} {length reader cells base}
    {i : OrdinaryRuntime.Installation} {workers globals prior specText specResult seeds env out}
    (source : i.Original workers file (PackageReaders.completionCalls file length reader cells base)
      (ControlNative.PackageBody.ordinaryCalls file length reader cells base)
      globals prior specText specResult seeds env out)
    (outside : (packageHeader file.prefixBytes globals prior).inAction = false)
    (room : prior.completed < prior.routines.length)
    (installed : MaskEdges info caller (out.info.routineAt out.info.completed).directCallees) :
    (∀ row ∈ i.code.init.outputs, ExpressionEdges info caller row.input.value) ∧
      BlockEdges info caller i.code.statements := by
  let h := packageHeader file.prefixBytes globals prior
  have slot : h.index - 1 < h.signature.info.routines.length := by
    change prior.completed + 1 - 1 < (readSignature file.prefixBytes globals prior true).info.routines.length
    rw [Nat.add_one_sub_one, (readSignature_tables file.prefixBytes globals prior).lengths.2]
    exact room
  rw [(source.metadata outside slot).1] at installed
  have scanned := return_edges source.returned installed
  rw [OrdinarySource.current_scan outside] at scanned
  have body := block_edges (info := info) (caller := caller) source.source.original.masks
  obtain ⟨entry, block⟩ := (body (union_width _ _)).2 scanned
  have outputs : MaskEdges info caller i.ready.prefixCallees := MaskEdges.right entry
  rw [source.prelude.outputCallees] at outputs
  exact ⟨(output_edges h.catalog _ _ outputs).2, block⟩

/-- The stored result of each ordinary iteration survives all following
iterations and the native unit footer, including any expression functions. -/
theorem ordinary_rows {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result) :
    ∀ row ∈ rows, 0 < row.result.info.completed ∧ row.result.info.completed ≤ result.info.routines.length ∧
      result.info.routineAt row.result.info.completed = row.result.info.routineAt row.result.info.completed := by
  induction history with
  | finished => simp
  | @added row later result _ _ parsed advanced rest ih =>
    intro seen member
    rcases List.mem_cons.mp member with equal | following
    · subst seen
      change Completion.run expression calls text row.before.globals row.before.info = row.result at parsed
      have live : (Completion.run expression calls text row.before.globals row.before.info).globals.position ≠ 0 := by
        rw [parsed]
        exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
      have tables := Completion.accepted_tables live
      dsimp only at tables
      rw [parsed] at tables
      have positive : 0 < row.result.info.completed := by rw [tables.1]; exact Nat.succ_pos _
      have kept := PackageUnit.routine_prefix (base := base) (expression := expression) (calls := calls) rest
      exact ⟨positive, by rw [kept.count]; exact tables.2.1, kept.rows _ positive (Nat.le_refl _)⟩
    · exact ih seen following

end Silver.Packages.ProtectedObjects.Locking

namespace Silver.Packages.ProtectedObjects.OrdinaryRuntime
open ScalarFunctions.ExpressionFunctions

/-- Scope comes from the same source installation chain as the final
library. This quantifier includes unused ordinary procedures. -/
theorem Inventory.outside {workers file calls decl text spec seeds p lib rows finalP final checks}
    (inventory : Inventory workers file calls decl text spec seeds p lib rows finalP final checks) :
    ∀ row ∈ rows, (packageHeader file.prefixBytes row.before.globals row.before.info).inAction = false := by
  induction inventory with
  | nil => simp
  | cons row _ ih => exact List.forall_mem_cons.mpr ⟨row.outside, ih⟩

end Silver.Packages.ProtectedObjects.OrdinaryRuntime
