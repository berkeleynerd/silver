module

public import Silver.ScalarWorkerBoundFormals
public import Silver.ScalarWorkerBoundPacked

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission

open PackageBindings ApplicationUnits ApplicationPackageNames StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {ctx : CurrentTools.Context} {sources : Bundle}

private theorem spec_name {n : NameSpan} (valid : sources.Valid)
    (named : validName (metadataText (sources.pool.take sources.used)) n = true)
    (bounded : inUnit n (sources.units .packageSpecification) = true) :
    validName (metadataText (sources.prefix .packageSpecification)) n = true := by
  have shorter : sources.prefix .packageSpecification <+: sources.pool.take sources.used := by
    have bound := sources.span_bounds valid .packageSpecification
    apply List.take_prefix_take_left
    omega
  obtain ⟨rest,same⟩ := shorter
  rw [← same] at named
  have span := of_decide_eq_true (Bool.and_eq_true_iff.mp named).1
  have size := sources.prefix_length valid .packageSpecification
  simp only [inUnit, decide_eq_true_eq] at bounded
  dsimp only [metadataText] at span
  rw [List.length_append] at span
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl, ?_, ?_, span.2.2.2.1, span.2.2.2.2.1, ?_⟩, ?_⟩
  · dsimp only [metadataText]
    omega
  · dsimp only [metadataText]
    omega
  · dsimp only [metadataText]
    omega
  · have name := (Bool.and_eq_true_iff.mp named).2
    dsimp only [metadataText, ApplicationUnits.Native.SourceValue.slice] at name ⊢
    rw [List.drop_append_of_le_length (by omega :
      ((n.first : Int) - 1).toNat ≤ (sources.prefix .packageSpecification).length)] at name
    rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)] at name
    exact name

namespace Inventory

variable (a : Inventory ctx sources)

theorem same_object :
    a.original.finalInfo.protectedObject = a.original.toStart.signature.info.protectedObject := by
  have live := a.original.done
  rw [← a.original.ordinary] at live
  have object := Completion.accepted_owner live
  rw [a.original.ordinary] at object
  exact object.trans (a.prefix.body.owner.trans (Prefix.header_fields a.original.started).2.1)

theorem object_in_spec :
    validName (metadataText (sources.prefix .packageSpecification))
      a.original.toStart.signature.info.protectedObject = true := by
  have present : a.original.finalInfo.protectedObject ≠ {} := by
    intro absent
    have zero := absent_count a.final absent
    have three : a.original.finalInfo.protectedRoutineCount = 3 := (roles a).2.protectedCount
    omega
  have valid := completeMetadata_valid a.final
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  have header := valid.2.2.2.1
  simp only [protectedHeaderValid, Bool.and_eq_true, and_assoc, present, decide_false, Bool.false_or,
    a.layout] at header
  rw [← a.same_object]
  exact spec_name a.original.valid header.1 header.2.1

/-- The two task declaration identifiers still differ on the full input
and retain their original restrictions against the package, object and helper. -/
theorem packed_shape :
    ScalarReader.Shape (sources.pool.take sources.used) a.original.toStart.signature.info
      a.original.toStart.names := by
  have shape := (roles a).1
  have valid := a.original.valid
  obtain ⟨_, footer⟩ := a.declaration_footer
  have unit := Packed.right (Bool.and_eq_true_iff.mp footer).1
  refine ⟨shape.protectedCount, shape.routineCount, shape.two, ?_, shape.full_distinct valid, ?_⟩
  · intro d member
    exact Packed.allowed valid unit a.object_in_spec (shape.names d member)
  · intro d member
    have name := shape.names d member
    simp only [Reader.allowed, Bool.and_eq_true] at name
    exact (ScalarReader.packed_eq valid name.1.1.1.1 a.original.named).trans (shape.fresh d member)

/-- Every task and every captured use in either legal order is bound on
the original packed input. Declaration and body positions are disjoint
within their own units, including sites in distinct task bodies. -/
theorem packed :
    let text := sources.pool.take sources.used
    let ds := a.original.toStart.names
    let ws := a.original.workers
    ScalarReader.Shape text a.original.toStart.signature.info ds ∧
    ds.Pairwise (fun l r => l.after ≤ r.first) ∧
    (ws.flatMap ScalarReader.Worker.names).Pairwise (fun l r => l.after ≤ r.first) ∧
    ∀ w ∈ ws, inUnit w.declaration (sources.units .packageSpecification) = true ∧
      ScalarReader.Bound text a.original.finalInfo ds w ∧
      ∀ n ∈ w.names, validName (metadataText text) n = true ∧
        inUnit n (sources.units .packageBody) = true := by
  obtain ⟨_, order, _⟩ := a.body_footer
  exact ⟨a.packed_shape, (ScalarReader.declarations_order a.original.declarations).disjoint,
    order.disjoint, fun w h => ⟨(a.declaration_origin w h).1, a.packed_bound w h, (a.sites w h).2⟩⟩

end Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
