module

public import Silver.ProtectedActionRowSources
public import Silver.ProtectedOrdinaryStateOrigins

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageFrameLayout ApplicationPackageObjectRows ApplicationPackageInitializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ActionSource

/-- Both current completion arms restore their incoming visible bindings.
Only the cursor advances; the source identities remain valid when a protected
component and an ordinary object have the same spelling. -/
theorem accepted_routine_sources {expression calls specText constants text globals info}
    (prior : RoutineSources specText constants text globals info)
    (domain : BodyFrame.CompletionDomain (Completion.step expression calls).read text)
    (positive : (Completion.run expression calls text globals info).globals.position ≠ 0) :
    let out := Completion.run expression calls text globals info
    RoutineSources specText constants text out.globals out.info := by
  obtain ⟨_, _, _, _, arm, parsed, installed⟩ := Completion.accepted_arm positive
  have forward := (Completion.arm_progress parsed).1
  have typed := domain globals info prior.reader prior.typed positive
  change ReaderFrame text (Completion.run expression calls text globals info).globals ∧
    (Completion.run expression calls text globals info).info.Typed at typed
  have tables := (Completion.accepted_tables positive).2.2.2.1
  have states := (Completion.accepted_tables positive).2.2.1
  rw [installed] at typed tables states ⊢
  let h := packageHeader text globals info
  let out := arm.install h globals
  have exports : out.info.exports = info.exports := by
    have kept := congrArg Metadata.exports (readSignature_exec text globals info true).retains_fields
    change (readSignature text globals info true).info.exports = info.exports
    simpa only [SignatureStates.unchangedFields] using kept
  refine ⟨?_, typed.1, typed.2, Nat.lt_trans prior.separated forward, ?_, ?_,
    prior.declared.of_declarations tables.declared tables.routineDeclarations,
    prior.interfaces.of_declarations tables.declared tables.routineDeclarations, ?_⟩
  · rw [states]
    exact prior.frame.at_position (Nat.le_of_lt forward)
  · rw [states]
    exact prior.declarations
  · rw [states]
    exact prior.bounds
  · intro item member
    rw [exports] at member
    exact Nat.lt_trans (prior.exports item member) forward

/-- The complete ordinary suffix supplies every routine's original source
frame independently of the callable-prefix induction. -/
theorem current_routine_sources {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {specText constants text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result)
    (domain : BodyFrame.CompletionDomain (Completion.step expression calls).read text)
    (prior : RoutineSources specText constants text before.globals before.info) (first : Nat)
    (started : first ≤ before.globals.position) :
    result.info.Typed ∧ ∀ row ∈ rows,
      RoutineSources specText constants text row.before.globals row.before.info ∧
      RoutineSources specText constants text row.result.globals row.result.info ∧
      first ≤ row.before.globals.position := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact ⟨prior.typed, by simp⟩
  | @added row later result phase pending read advanced rest ih =>
    change Completion.run expression calls text row.before.globals row.before.info = row.result at read
    have positive : (Completion.run expression calls text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [read]
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
    have next := accepted_routine_sources prior domain positive
    rw [read] at next
    have tail := ih next (Nat.le_trans started (Nat.le_of_lt advanced))
    refine ⟨tail.1, ?_⟩
    intro seen member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨prior, next, started⟩
    · exact tail.2 seen later

end Silver.Packages.ProtectedObjects.OrdinarySource
