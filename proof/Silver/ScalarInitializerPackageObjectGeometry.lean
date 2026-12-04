module

public import Silver.ScalarInitializerPackageObjectRows
public import Silver.ApplicationPackageObjectCursors

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Compose ApplicationPackageDeclarations ApplicationPackageNames ApplicationPackageObjectRows

/-- The unchanged name/type prefix places the mixed initializer strictly after
the defining name. These bounds come from the physical tokens, independently
of whether the initializer contains calls. -/
theorem type_window {calls : Calls} {s out : Frame}
    (reader : BooleanElaboration.Native.Reader) (base : calls.base = modelObjectCalls reader)
    (colon : s.colonEnd = fixedAfter s.text s.last ":" false)
    (constant : s.constantEnd = fixedAfter s.text s.colonEnd "constant" true)
    (present : s.colonEnd ≠ 0) (read : typeStep calls s = some out) :
    s.last < out.result.object.initFirst ∧ out.result.object.initFirst ≤ s.text.length + 1 := by
  have colonWindow := fixed_window (by decide : 0 < ":".toList.length) (colon ▸ present)
  let position := if s.constantEnd = 0 then s.colonEnd else s.constantEnd
  have selected : s.last ≤ position ∧ position ≤ s.text.length + 1 := by
    dsimp only [position]
    split
    · exact ⟨Nat.le_of_lt (colon ▸ colonWindow.1), colon ▸ colonWindow.2⟩
    · rename_i presentWord
      have wordWindow := fixed_window (by decide : 0 < "constant".toList.length) (constant ▸ presentWord)
      rw [← constant] at wordWindow
      rw [← colon] at colonWindow
      exact ⟨by omega, wordWindow.2⟩
  let mark := packageTypeAt s.text s.result.object.frame s.info position
  let constraint := if mark.kind = .integer then
    scalarConstraintAt s.text mark.after s.result.object.frame.scalarNames mark.bounds
    else (⟨mark.after, mark.bounds⟩ : ScalarConstraintResult)
  simp only [typeStep, base, modelObjectCalls] at read
  change (if mark.after = 0 then none else
    if skipAt s.text (fixedAfter s.text constraint.after ":=" false) = 0 then none else
      some {s with constraint, result := ⟨{s.result.object with
        constantObject := decide (s.constantEnd ≠ 0), mark := {mark with bounds := constraint.bounds},
        initFirst := skipAt s.text (fixedAfter s.text constraint.after ":=" false)}, s.result.reads⟩}) = some out at read
  split at read
  · contradiction
  · rename_i typed
    have marked := ApplicationPackageObjectRows.type_window selected.2 typed
    have prior : constraint.after ≠ 0 → s.last ≤ constraint.after := by
      intro constrained
      dsimp only [constraint] at constrained ⊢
      by_cases integer : mark.kind = .integer
      · rw [ite_eq_left integer] at constrained ⊢
        exact Nat.le_trans selected.1 (Nat.le_trans (Nat.le_of_lt marked.1)
          (constraint_window marked.2 constrained).1)
      · rw [ite_eq_right integer] at constrained ⊢
        exact Nat.le_trans selected.1 (Nat.le_of_lt marked.1)
    split at read
    · contradiction
    · rename_i initialized
      cases read
      exact initializer_start prior initialized

/-- A successful semicolon check consumes the complete initializer and moves
the declaration cursor forward within the original source. -/
theorem finish_window {calls : Calls} {s : Frame}
    (take : calls.base.take = tokenAfter)
    (accepted : (finish calls s).object.frame.position ≠ 0) :
    s.result.object.initAfter < (finish calls s).object.frame.position ∧
      (finish calls s).object.frame.position ≤ s.text.length + 1 ∧
      (finish calls s).object.name = s.result.object.name ∧
      (finish calls s).object.initFirst = s.result.object.initFirst ∧
      (finish calls s).object.initAfter = s.result.object.initAfter := by
  dsimp only [finish] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i advances
    rw [ite_eq_right advances]
    change calls.base.take s.text s.result.object.initAfter (.symbol ";") ≠ 0 at accepted
    rw [take] at accepted ⊢
    have window := fixed_window (by decide : 0 < ";".toList.length) accepted
    exact ⟨window.1, window.2, rfl, rfl, rfl⟩

/-- Every stage retains its original source and header inputs. Only the
explicit result and constraint records can change during this declaration. -/
theorem name_header {calls : Calls} {s out : Frame} (read : nameStep calls s = some out) :
    {out with result := s.result, constraint := s.constraint} = s := by
  unfold nameStep at read
  repeat' first | (solve | cases read <;> rfl) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

theorem type_header {calls : Calls} {s out : Frame} (read : typeStep calls s = some out) :
    {out with result := s.result, constraint := s.constraint} = s := by
  unfold typeStep at read
  repeat' first | (solve | cases read <;> rfl) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

theorem scalar_header {calls : Calls} {s out : Frame} (read : scalarStep calls s = some out) :
    {out with result := s.result, constraint := s.constraint} = s := by
  unfold scalarStep at read
  repeat' first | (solve | cases read <;> rfl) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

theorem boolean_header {calls : Calls} {s out : Frame} (read : booleanStep calls s = some out) :
    {out with result := s.result, constraint := s.constraint} = s := by
  unfold booleanStep at read
  repeat' first | (solve | cases read <;> rfl) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

end Silver.ScalarFunctions.Initializers.PackageObjectNative
