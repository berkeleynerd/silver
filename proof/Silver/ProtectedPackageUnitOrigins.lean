module

public import Silver.ProtectedPackageStatePrefix

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open Compose PackageBindings ApplicationNative ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions.PackageNative

namespace Completion

/-- Completion installs the original signature result without changing its
unit-span table, in both expression and ordinary-body arms. -/
theorem accepted_units {text globals info expression calls}
    (present : (run expression calls text globals info).globals.position ≠ 0) :
    (run expression calls text globals info).info.units = info.units := by
  obtain ⟨_, _, _, _, result, _, installed⟩ := accepted_arm present
  rw [installed]
  exact readSignature_units text globals info true

end Completion

namespace BodyFrame

theorem Completions.units {expression completion text inner info rows result}
    (history : Completions (Completion.step expression completion) text inner info rows result)
    (present : result.globals.position ≠ 0) : result.info.units = info.units := by
  induction history with
  | done => rfl
  | rejected => exact False.elim (present rfl)
  | next inside moved rest ih =>
    have live := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) moved)
    exact (ih present).trans (Completion.accepted_units live)

theorem BodyRead.units {expression completion text outer info result}
    (body : BodyRead (Completion.step expression completion) text outer info result) :
    result.info.units = info.units := by
  obtain ⟨saved, inner, rows, ended, entry, completed, positive, _, _, _, metadata, _, _⟩ := body.source
  rw [metadata]
  have savedUnits : saved.units = info.units := by rw [entry.name]
  exact (completed.units positive).trans savedUnits

end BodyFrame

namespace PackageUnit
open ApplicationPackageUnit.Native

theorem header_units (calls : UnitCalls) (locals : Locals) :
    ((prefixStep calls (initializedLocals calls locals)).locals .metadata "info").units =
      (locals .metadata "info").units := by
  rw [prefixStep_info]
  split <;> simp only [(initializedLocals_fields calls locals).2.1]

private theorem objects_units {calls text before rows after}
    (history : StateObjects calls text before rows after) : after.info.units = before.info.units := by
  induction history with
  | finished => rfl
  | added _ _ _ _ _ _ _ ih => exact ih

private theorem routines_units {base : UnitCalls} {expression : RunExpression} {completion : Completion.Calls}
    {text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression completion} text before rows result) :
    result.info.units = before.info.units := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    rfl
  | @added row later result phase pending parsed advanced rest ih =>
    change Completion.run expression completion text row.before.globals row.before.info = row.result at parsed
    have present : (Completion.run expression completion text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [parsed]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
    have same := Completion.accepted_units present
    rw [parsed] at same
    exact ih.trans same

/-- The full accepted history preserves the original unit table through the
protected pass, object declarations, ordinary completions and footer. -/
theorem History.units {base expression completion locals result}
    (history : History base expression completion locals result) :
    result.info.units = (locals .metadata "info").units := by
  have suffix := (routines_units history.suffix.completions).trans
    (objects_units history.suffix.declarations)
  rcases history.route with ⟨_, ordinary⟩ | ⟨_, body, declared⟩
  · rw [ordinary] at suffix
    exact suffix.trans (header_units _ _)
  · rw [declared] at suffix
    exact suffix.trans (body.units.trans (header_units _ _))

end PackageUnit
end Silver.Packages.ProtectedObjects
