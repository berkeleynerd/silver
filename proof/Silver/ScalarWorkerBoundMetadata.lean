module

public import Silver.ScalarWorkerBoundBody
public import Silver.StaticTaskBoundMetadata

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission

open Compose PackageBindings ApplicationUnits ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageNames StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem start_footer {calls : UnitCalls} {text frame info outer}
    (read : startUnit calls text frame info = .continued outer) :
    outer.info.protectedSpecEnd = info.protectedSpecEnd := by
  dsimp only [startUnit] at read
  split at read
  · contradiction
  · split at read
    · contradiction
    · cases read
      rfl

private theorem completion_footer {text frame info expression calls result}
    (accepted : Completion.run expression calls text frame info = result)
    (live : result.globals.position ≠ 0) :
    result.info.protectedSpecEnd = info.protectedSpecEnd := by
  subst result
  obtain ⟨_, _, _, _, result, _, installed⟩ := Completion.accepted_arm live
  rw [installed]
  have kept := congrArg Metadata.protectedSpecEnd (readSignature_exec text frame info true).retains_fields
  exact kept

structure RoutineSpan (sources : Bundle) (info : Metadata) (i : Nat) : Prop where
  declared : inUnit (info.routineAt i).specName (sources.units .packageSpecification) = true
  defined : inUnit (info.routineAt i).bodyName (sources.units .packageBody) = true
  matched : sameName (metadataText (sources.pool.take sources.used)) (info.routineAt i).specName
    (info.routineAt i).bodyName = true
  first : (info.routineAt i).specFirst ≤ (info.routineAt i).specName.first
  after : (info.routineAt i).specName.after < (info.routineAt i).specAfter
  spec : inUnit ⟨(info.routineAt i).specFirst,(info.routineAt i).specAfter⟩
    (sources.units .packageSpecification) = true
  body : inUnit ⟨(info.routineAt i).bodyFirst,(info.routineAt i).bodyAfter⟩
    (sources.units .packageBody) = true

namespace Inventory

variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources)

theorem closing :
    a.original.finalInfo.protectedSpecEnd = a.original.spec.info.protectedSpecEnd := by
  obtain ⟨_, _, _, _, entry, history, live, _, _, _, footer, _⟩ := a.prefix.body.source
  have kept := BoundMetadata.kept history live
  rw [entry.name] at kept
  have body : a.prefix.protectedBody.info.protectedSpecEnd = a.prefix.outer.info.protectedSpecEnd := by
    rw [footer]
    exact kept.closing
  have declared := congrArg Metadata.protectedSpecEnd
    (readSignature_exec (sources.prefix .packageSpecification) a.original.spec.exports
      a.original.spec.info false).retains_fields
  exact (completion_footer a.original.ordinary a.original.done).trans
    (body.trans ((start_footer a.original.started).trans declared))

theorem routine_valid (i : Nat) (positive : 1 ≤ i) (bound : i ≤ 4) :
    routineValid (metadataText (sources.pool.take sources.used)) a.original.finalInfo i = true :=
  validMetadata_routine (completeMetadata_valid a.final) positive
    (Nat.le_trans bound (Nat.le_of_eq (roles a).2.routineCount.symm))

theorem routine_span (i : Nat) (positive : 1 ≤ i) (bound : i ≤ 4) :
    RoutineSpan sources a.original.finalInfo i := by
  have row := a.routine_valid i positive bound
  have active : i ≤ a.original.finalInfo.completed :=
    Nat.le_trans bound (Nat.le_of_eq (roles a).2.completed.symm)
  simp only [routineValid, Bool.and_eq_true, ite_eq_left active, a.layout] at row
  have spec := row.1.1.1.1.1.1.1
  have impl := row.2.1
  obtain ⟨low, first, after, hi⟩ := of_decide_eq_true spec.2
  obtain ⟨start, named, stop, last⟩ := of_decide_eq_true impl.2
  have decl := spec.1.2
  have body := impl.1.1
  simp only [inUnit, decide_eq_true_eq] at decl body
  refine ⟨spec.1.2, impl.1.1, impl.1.2, first, after, ?_, ?_⟩
  · exact decide_eq_true ⟨low, Nat.lt_of_le_of_lt first (Nat.lt_trans decl.2.1 after), hi⟩
  · exact decide_eq_true ⟨start, Nat.lt_of_le_of_lt named (Nat.lt_trans body.2.1 stop), last⟩

theorem before_protected_end (i : Nat) (positive : 1 ≤ i) (bound : i ≤ 3) :
    (a.original.finalInfo.routineAt i).specAfter ≤ a.original.finalInfo.protectedSpecEnd.first := by
  have row := a.routine_valid i positive (by omega)
  have protectedRow : i ≤ a.original.finalInfo.protectedRoutineCount :=
    Nat.le_trans bound (Nat.le_of_eq (roles a).2.protectedCount.symm)
  simp only [routineValid, Bool.and_eq_true, ite_eq_left protectedRow] at row
  exact (of_decide_eq_true row.1.1.1.1.2.1.1.1.1.1).2

theorem parameter_site (i : Nat) (positive : 1 ≤ i) (bound : i ≤ 3) :
    let info := a.original.finalInfo
    validName (metadataText (sources.pool.take sources.used)) (info.parameterAt i).specName = true ∧
      inUnit (info.parameterAt i).specName (sources.units .packageSpecification) = true := by
  have checked := a.signatures
  simp only [Admission.signatures, Bool.and_eq_true, decide_eq_true_eq] at checked
  have count : a.original.finalInfo.parameters.length = 3 := checked.1.1.1.1.1.1.2
  have row := validMetadata_parameter (completeMetadata_valid a.final) positive
    (Nat.le_trans bound (Nat.le_of_eq count.symm))
  simp only [parameterValid, Bool.and_eq_true, a.layout] at row
  exact row.1

end Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
