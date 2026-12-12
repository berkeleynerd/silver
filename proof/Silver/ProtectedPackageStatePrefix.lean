module

public import Silver.ProtectedPackageUnitHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open Compose PackageBindings ApplicationNative ApplicationPackageBodies
open ScalarFunctions.ExpressionFunctions.PackageNative

namespace BodyFrame

/-- Every reached current completion retains the initialized state table.
The rejected constructor is excluded by the actual final cursor, not by an
additional input restriction. -/
theorem Completions.states {expression completion text inner info rows result}
    (history : Completions (Completion.step expression completion) text inner info rows result)
    (present : result.globals.position ≠ 0) : result.info.states = info.states := by
  induction history with
  | done => rfl
  | rejected => exact False.elim (present rfl)
  | next inside moved rest ih =>
    have live := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) moved)
    exact (ih present).trans (Completion.accepted_tables live).2.2.1

/-- Protected body entry and exit write their names; the complete operation
history preserves the original specification's cell table between them. -/
theorem BodyRead.states {expression completion text outer info result}
    (body : BodyRead (Completion.step expression completion) text outer info result) :
    result.info.states = info.states := by
  obtain ⟨saved, inner, rows, ended, entry, completed, positive, _, _, _, metadata, _, _⟩ := body.source
  rw [metadata]
  have savedStates : saved.states = info.states := by rw [entry.name]
  exact (completed.states positive).trans savedStates

end BodyFrame

namespace PackageUnit
open ApplicationPackageUnit.Native

/-- A complete accepted unit history records which source-selected body route
reached the suffix and retains the incoming specification state prefix. -/
structure History (base : UnitCalls) (expression : RunExpression) (completion : Completion.Calls)
    (locals : Locals) (result : ApplicationAdmission.BodyResult) where
  before : UnitState
  route :
    let step := Completion.step expression completion
    let calls := {base with completionAt := step.read}
    let header := prefixStep calls (initializedLocals calls locals)
    let text := header.locals .source "text"
    let outer := header.locals .state "globals"
    let info := header.locals .metadata "info"
    let body := BodyFrame.readBody step text outer info
    (info.protectedObject = {} ∧ before = stateAt header.locals .objects) ∨
      (info.protectedObject ≠ {} ∧ BodyFrame.BodyRead step text outer info body ∧
        before = ⟨body.globals, body.info, .objects⟩)
  suffix :
    let calls := {base with completionAt := (Completion.step expression completion).read}
    let header := prefixStep calls (initializedLocals calls locals)
    SuffixHistory calls (header.locals .source "text") before result
  statePrefix : before.info.states = (locals .metadata "info").states

theorem History.states {base expression completion locals result}
    (history : History base expression completion locals result) :
    result.info.states = (locals .metadata "info").states ++
      history.suffix.objects.map (fun row => stateDeclaration row.object) := by
  rw [history.suffix.states, history.statePrefix]

/-- Acceptance of the full current unit supplies both the actual body route
and its complete suffix. No empty-state or absent-owner premise is used. -/
theorem read_history (base : UnitCalls) (expression : RunExpression) (completion : Completion.Calls)
    (locals : Locals)
    (accepted : (read {base with completionAt := (Completion.step expression completion).read} locals).accepted = true) :
    Nonempty (History base expression completion locals
      (read {base with completionAt := (Completion.step expression completion).read} locals)) := by
  have tables := header_tables {base with completionAt := (Completion.step expression completion).read} locals
  rcases accepted_history base expression completion locals accepted with
    ⟨absent, ⟨suffix⟩⟩ | ⟨declared, body, ⟨suffix⟩⟩
  · exact ⟨⟨_, .inl ⟨absent, rfl⟩, suffix, tables.2.1⟩⟩
  · exact ⟨⟨_, .inr ⟨declared, body, rfl⟩, suffix, body.states.trans tables.2.1⟩⟩

end PackageUnit
end Silver.Packages.ProtectedObjects
