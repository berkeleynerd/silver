module

public import Silver.ProtectedAliProducer

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
open PackageBindings
open Driver (Job)

variable {unit : Job}

private theorem spelling_bounds (unit : Job) (span : NameSpan) :
    (spelling unit span).length ≤ span.after - span.first ∧
    (spelling unit span).length ≤ maxSourceLength := by
  unfold spelling
  split
  · rename_i valid
    simp only [validName, Bool.and_eq_true, decide_eq_true_eq] at valid
    simp only [ApplicationUnits.Native.SourceValue.slice, List.length_map, List.length_take]
    omega
  · simp

/-- Charge the package name to its equal-length occurrence in the body.
The specification precedes that occurrence and Main follows the body. -/
private theorem Capacities.package_room (sizes : Capacities unit) :
    (unitName unit).length + (unit.analysis.packageInfo.units .packageSpecification).after ≤
      maxSourceLength := by
  have complete := sizes.complete
  simp only [completeMetadata, Bool.and_eq_true] at complete
  have present := Nat.ne_of_gt (of_decide_eq_true complete.1.1.2)
  have valid := complete.1.1.1
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  have pool := of_decide_eq_true valid.1
  have body := valid.2.2.2.2.1
  simp only [present, ↓reduceIte, inUnit, sameName, Named.equalName, Bool.and_eq_true,
    decide_eq_true_eq] at body
  simp only [Metadata.unitLayout] at pool
  simp only [unitName, Driver.packageName, String.toList_ofList, List.length_map,
    ApplicationUnits.Native.SourceValue.slice, List.length_take]
  omega

theorem Capacities.singleton (sizes : Capacities unit) : (objectName unit).length ≤ maxWord := by
  have valid := completeMetadata_valid sizes.complete
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  have header := valid.2.2.2.1
  simp only [protectedHeaderValid, Bool.and_eq_true, and_assoc] at header
  have inside : unit.analysis.packageInfo.protectedObject.after ≤
      (unit.analysis.packageInfo.units .packageSpecification).after := by
    rcases Bool.or_eq_true_iff.mp header.1 with absent | declared
    · rw [of_decide_eq_true absent]
      exact Nat.zero_le _
    · exact (of_decide_eq_true (Bool.and_eq_true_iff.mp declared).2).2.2
  have room := sizes.package_room
  have owner := (spelling_bounds unit unit.analysis.packageInfo.protectedObject).1
  rw [objectName, List.length_append, List.length_append, show separator.length = 2 by rfl, maxWord]
  omega

/-- A protected row orders its object before its operation. Their two
spans share the specification, leaving just "__" and "T__" to add. -/
private theorem Capacities.routine_width (sizes : Capacities unit) {id : Nat}
    (positive : 0 < id) (active : id ≤ unit.analysis.packageInfo.routines.length) :
    (externalName unit (.caller (.routine id))).length ≤ maxWord := by
  have row := validMetadata_routine (completeMetadata_valid sizes.complete) positive active
  simp only [routineValid, Bool.and_eq_true, and_assoc] at row
  have nonempty := (of_decide_eq_true row.2.1).2.1
  have extent := of_decide_eq_true row.2.2.1
  have room := sizes.package_room
  have operation := (spelling_bounds unit (unit.analysis.packageInfo.routineAt id).specName).1
  simp only [externalName, List.length_append, maxWord]
  split
  · rename_i action
    have order := row.2.2.2.2.2.1
    simp only [action, ↓reduceIte, Bool.and_eq_true, and_assoc] at order
    have before := (of_decide_eq_true order.1).1
    have owner := (spelling_bounds unit unit.analysis.packageInfo.protectedObject).1
    simp only [objectName, List.length_append, show separator.length = 2 by rfl,
      show protectedSuffix.length = 3 by rfl]
    omega
  · rw [List.length_append, show separator.length = 2 by rfl]
    omega

private theorem local_width (unit : Job) (span : NameSpan) :
    (localPrefix ++ spelling unit span).length ≤ maxWord := by
  have bounded := (spelling_bounds unit span).2
  rw [List.length_append, show localPrefix.length = 6 by rfl, maxWord]
  omega

theorem Capacities.widths (sizes : Capacities unit) (s : Symbol) (active : s ∈ symbols unit) :
    (externalName unit s).length ≤ maxWord := by
  cases s with
  | caller who =>
    cases who with
    | main => change mainName.length ≤ maxWord; decide
    | routine id =>
      simp [symbols, packages, locals, ordinals] at active
      obtain ⟨i, bounded, rfl⟩ := active
      exact sizes.routine_width (Nat.succ_pos i) bounded
  | root => exact Nat.le_trans sizes.unitWidth (Nat.le_add_right _ _)
  | fn id | proc id => exact local_width _ _
  | runtime op => cases op <;> simp only [externalName] <;> decide

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
