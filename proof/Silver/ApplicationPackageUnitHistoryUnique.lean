module

public import Silver.ApplicationPackageAdmissionHistory

@[expose] public section

namespace Silver.ApplicationPackageBodies

private theorem stateObjects_same {calls text before rows final before' rows' final'}
    (one : StateObjects calls text before rows final) (two : StateObjects calls text before' rows' final')
    (start : before = before') : rows = rows' ∧ final = final' := by
  induction one generalizing before' rows' final' with
  | finished phase ended =>
    cases two with
    | finished => exact ⟨rfl, congrArg (fun s : UnitState => {s with phase := .routines}) start⟩
    | added _ selected _ _ _ _ _ =>
      rw [← start] at selected
      exact (ended selected).elim
  | @added row _ _ _ selected _ parsed _ _ _ ih =>
    cases two with
    | finished _ ended =>
      rw [← start] at ended
      exact (ended selected).elim
    | @added row' _ _ _ _ _ parsed' _ _ rest' =>
      have object := parsed.symm.trans ((congrArg
        (fun s : UnitState => calls.objectAt text s.globals s.info false) start).trans parsed')
      have same : row = row' := congr (congrArg StateObject.mk start) object
      cases same
      obtain ⟨suffix, finish⟩ := ih rest' rfl
      exact ⟨congrArg (List.cons _) suffix, finish⟩

theorem StateObjects.unique {calls text before rows final rows' final'}
    (one : StateObjects calls text before rows final) (two : StateObjects calls text before rows' final') :
    rows = rows' ∧ final = final' :=
  stateObjects_same one two rfl

private theorem routineHistory_same {calls text before rows final before' rows' final'}
    (one : RoutineHistory calls text before rows final) (two : RoutineHistory calls text before' rows' final')
    (start : before = before') : rows = rows' ∧ final = final' := by
  induction one generalizing before' rows' final' with
  | finished _ allRead footer =>
    cases two with
    | finished _ _ footer' =>
      rw [← start] at footer'
      exact ⟨rfl, UnitStep.returned.inj (footer.symm.trans footer')⟩
    | added _ pending _ _ _ =>
      rw [← start] at pending
      exact (Nat.not_lt_of_ge allRead pending).elim
  | @added row _ _ _ pending read _ _ ih =>
    cases two with
    | finished _ allRead _ =>
      rw [← start] at allRead
      exact (Nat.not_lt_of_ge allRead pending).elim
    | @added row' _ _ _ _ read' _ rest' =>
      have result := read.symm.trans ((congrArg
        (fun s : UnitState => calls.completionAt text s.globals s.info) start).trans read')
      have same : row = row' := congr (congrArg RoutineRead.mk start) result
      cases same
      obtain ⟨suffix, finish⟩ := ih rest' rfl
      exact ⟨congrArg (List.cons _) suffix, finish⟩

theorem RoutineHistory.unique {calls text before rows final rows' final'}
    (one : RoutineHistory calls text before rows final) (two : RoutineHistory calls text before rows' final') :
    rows = rows' ∧ final = final' :=
  routineHistory_same one two rfl

/-- The native entry step fixes the first frame. The two guarded loops then
determine every object and completion, including both sides of their boundary. -/
theorem BodyHistory.unique {reader calls sources specification result}
    (one two : BodyHistory reader calls sources specification result) : one = two := by
  rcases one with ⟨entry, objects, next, rows, entered, _, decls, routines, _, _⟩
  rcases two with ⟨entry', objects', next', rows', entered', _, decls', routines', _, _⟩
  cases UnitStep.continued.inj (entered.symm.trans entered')
  obtain ⟨sameObjects, sameNext⟩ := decls.unique decls'
  cases sameObjects
  cases sameNext
  cases (routines.unique routines').1
  rfl

end Silver.ApplicationPackageBodies

namespace Silver.ApplicationAdmission

theorem ParsedPackage.unique {reader completion calls sources result}
    (one two : ParsedPackage reader completion calls sources result) : one = two := by
  rcases one with ⟨spec, body, specified, _, parsed, _, history, _, _⟩
  rcases two with ⟨spec', body', specified', _, parsed', _, history', _, _⟩
  cases specified.symm.trans specified'
  cases parsed.symm.trans parsed'
  cases history.unique history'
  rfl

end Silver.ApplicationAdmission
