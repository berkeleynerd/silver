module

public import Silver.ProtectedEdgeFlags
public import Silver.ProtectedActionRowAssociation

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Locking
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- Ordinary procedures see an earlier completed prefix. Comparing that
prefix with the final graph needs the object name, protection boundary
and earlier signed routine rows, including their original acquisition bits. -/
structure CatalogPrefix (prior final : Metadata) : Prop where
  owner : final.protectedObject = prior.protectedObject
  scope : final.protectedRoutineCount = prior.protectedRoutineCount
  active : prior.completed ≤ final.routines.length
  rows : ∀ id, 0 < id → id ≤ prior.completed → final.routineAt id = prior.routineAt id

theorem CatalogPrefix.earlier {prior middle final}
    (view : CatalogPrefix middle final)
    (kept : PackageUnit.RetainedPrefix prior middle)
    (owner : middle.protectedObject = prior.protectedObject) : CatalogPrefix prior final :=
  ⟨view.owner.trans owner, view.scope.trans kept.routineScope, Nat.le_trans kept.completed view.active,
    fun id pos available => (view.rows id pos (Nat.le_trans available kept.completed)).trans (kept.rows id pos available)⟩

theorem CatalogPrefix.signed {prior final}
    (view : CatalogPrefix prior final) (text : Source) (globals : ParserState) :
    CatalogPrefix (packageHeader text globals prior).signature.info final := by
  have fields := (readSignature_exec text globals prior true).retains_fields
  have same : (packageHeader text globals prior).signature.info.completed = prior.completed :=
    by simpa only [packageHeader, SignatureStates.unchangedFields] using congrArg Metadata.completed fields
  have owner : (packageHeader text globals prior).signature.info.protectedObject = prior.protectedObject :=
    by simpa only [packageHeader, SignatureStates.unchangedFields] using congrArg Metadata.protectedObject fields
  have scope : (packageHeader text globals prior).signature.info.protectedRoutineCount = prior.protectedRoutineCount :=
    by simpa only [packageHeader, SignatureStates.unchangedFields] using congrArg Metadata.protectedRoutineCount fields
  refine ⟨view.owner.trans owner.symm, view.scope.trans scope.symm, by rw [same]; exact view.active, ?_⟩
  intro id pos available
  rw [same] at available
  rw [view.rows id pos available]
  change prior.routineAt id = (readSignature text globals prior true).info.routineAt id
  simp only [Metadata.routineAt, List.getD_eq_getElem?_getD,
    (readSignature_tables text globals prior).otherRoutines (id - 1) (by omega : id - 1 ≠ prior.completed)]

/-- The current selection of each successive ordinary header, including
the owner name preserved by completions of either kind. -/
theorem catalog_prefixes {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result final}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result)
    (view : CatalogPrefix result.info final) :
    ∀ row ∈ rows, CatalogPrefix (packageHeader text row.before.globals row.before.info).signature.info final := by
  induction history with
  | finished => simp
  | @added row later result phase pending parsed advanced rest ih =>
    have full : RoutineHistory {base with completionAt := Completion.run expression calls}
        text row.before (row :: later) result := .added phase pending parsed advanced rest
    intro seen member
    rcases List.mem_cons.mp member with rfl | following
    · exact (view.earlier (PackageUnit.routine_prefix full) (PackageUnit.routine_owner full)).signed _ _
    · exact ih view seen following

def Acquires (info : Metadata) (id : Nat) : Prop :=
  holds info (.routine id) = true ∨ (info.routineAt id).acquiresProtected = true

private theorem Acquires.owned {text info id}
    (acquired : Acquires info id) (complete : completeMetadata text info = true)
    (positive : 0 < id) (active : id ≤ info.routines.length) : info.protectedObject ≠ {} := by
  intro absent
  have count := absent_count complete absent
  have outside : ¬id ≤ info.protectedRoutineCount := by omega
  rcases acquired with held | flagged
  · exact outside (of_decide_eq_true held).2
  · have all := (Bool.and_eq_true_iff.mp (completeMetadata_valid complete)).2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    have valid : routineValid text info (k + 1) = true :=
      List.all_eq_true.mp all k (List.mem_range.mpr (by omega))
    simp only [routineValid, Bool.and_eq_true] at valid
    have rule := valid.1.1.1.1.2
    simp only [outside, ↓reduceIte, flagged, decide_eq_true_eq] at rule
    exact rule.1 absent

theorem CatalogPrefix.acquiring {text final} {catalog : Visibility.Catalog} {id}
    (view : CatalogPrefix catalog.library final)
    (complete : completeMetadata text final = true) (allowed : catalog.allowsProtectedCalls = true)
    (acquired : Acquires final id) : AcquiringAt catalog id := by
  intro positive active
  have owner := acquired.owned complete positive (Nat.le_trans active view.active)
  rw [view.owner] at owner
  refine ⟨allowed, owner, Bool.or_eq_true_iff.mpr ?_⟩
  rcases acquired with held | flagged
  · left
    have within : id ≤ final.protectedRoutineCount := (of_decide_eq_true held).2
    rw [view.scope] at within
    exact decide_eq_true within
  · right
    rw [view.rows id positive active] at flagged
    exact flagged

end Silver.Packages.ProtectedObjects.Locking
