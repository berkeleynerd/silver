module

public import Silver.ProtectedBodyFrameTypes
public import Silver.ProtectedPackageUnitHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects.PackageUnit
open Compose Compose.Expressions PackageBindings ApplicationNative ApplicationPackageProcedure ApplicationPackageBodies
open ApplicationPackageUnit.Native ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions.PackageNative

/-- The complete Object callback contract used at each reached suffix row. -/
def ObjectDomain (calls : UnitCalls) (text : Source) : Prop :=
  ∀ frame info, ReaderFrame text frame → info.Typed →
    (calls.objectAt text frame info false).frame.position ≠ 0 →
      ReaderFrame text (calls.objectAt text frame info false).frame ∧
        (stateDeclaration (calls.objectAt text frame info false)).Typed

private theorem objects_domain {calls text before rows after}
    (history : StateObjects calls text before rows after) (objects : ObjectDomain calls text)
    (domain : UnitDomain text before) : UnitDomain text after := by
  induction history with
  | finished => exact ⟨domain.frame, domain.metadata⟩
  | @added row following final phase selected capacity parsed advanced writable rest ih =>
    have positive : (calls.objectAt text row.before.globals row.before.info false).frame.position ≠ 0 := by
      rw [parsed]
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
    have next := objects row.before.globals row.before.info domain.frame domain.metadata positive
    rw [parsed] at next
    exact ih ⟨next.1, append_state_typed domain.metadata _ next.2 capacity⟩

private theorem routines_typed {calls text before rows result}
    (history : RoutineHistory calls text before rows result)
    (completed : BodyFrame.CompletionDomain calls.completionAt text)
    (domain : UnitDomain text before) : result.info.Typed := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact domain.metadata
  | @added row later result phase pending parsed advanced rest ih =>
    have positive : (calls.completionAt text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [parsed]
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
    have next := completed row.before.globals row.before.info domain.frame domain.metadata positive
    rw [parsed] at next
    exact ih ⟨next.1, next.2⟩

theorem SuffixHistory.typed {calls text before result}
    (history : SuffixHistory calls text before result) (domain : UnitDomain text before)
    (objects : ObjectDomain calls text) (completed : BodyFrame.CompletionDomain calls.completionAt text) :
    result.info.Typed :=
  routines_typed history.completions completed (objects_domain history.declarations objects domain)

/-- The accepted current procedure joins either native body route to the
complete object/routine suffix. The initial state table is arbitrary and is
never replaced by an empty table premise. -/
theorem read_typed (base : UnitCalls) (expression : RunExpression) (completion : Completion.Calls)
    (locals : ApplicationNative.Locals) :
    let calls := {base with completionAt := Completion.run expression completion}
    let text := locals .source "text"
    ValidText text →
    (∀ state, startUnit calls text (locals .state "exports") (locals .metadata "info") = .continued state →
      UnitDomain text state) →
    ObjectDomain calls text → BodyFrame.CompletionDomain calls.completionAt text →
    (read calls locals).accepted = true → (read calls locals).info.Typed := by
  dsimp only
  let calls := {base with completionAt := Completion.run expression completion}
  let header := prefixStep calls (initializedLocals calls locals)
  let text := locals .source "text"
  intro valid start objects completed accepted
  have running := accepted_header accepted
  have started := startUnit_simulation calls locals
  change header.returned = false at running
  change startUnit calls text (locals .state "exports") (locals .metadata "info") =
    (if header.returned = true then .returned (observed header.locals)
      else .continued (stateAt header.locals .objects)) at started
  simp only [running, Bool.false_eq_true, ↓reduceIte] at started
  have initial : UnitDomain text (stateAt header.locals .objects) := start _ started
  have sameText : header.locals .source "text" = text :=
    (prefixStep_stable calls (initializedLocals calls locals)).1.trans (initializedLocals_fields calls locals).1
  have histories := accepted_history base expression completion locals accepted
  change ((header.locals .metadata "info").protectedObject = {} ∧
      Nonempty (SuffixHistory calls (header.locals .source "text") (stateAt header.locals .objects) (read calls locals))) ∨
    ((header.locals .metadata "info").protectedObject ≠ {} ∧
      BodyFrame.BodyRead (Completion.step expression completion) (header.locals .source "text")
        (header.locals .state "globals") (header.locals .metadata "info")
        (BodyFrame.readBody (Completion.step expression completion) (header.locals .source "text")
          (header.locals .state "globals") (header.locals .metadata "info")) ∧
      Nonempty (SuffixHistory calls (header.locals .source "text")
        ⟨(BodyFrame.readBody (Completion.step expression completion) (header.locals .source "text")
            (header.locals .state "globals") (header.locals .metadata "info")).globals,
         (BodyFrame.readBody (Completion.step expression completion) (header.locals .source "text")
            (header.locals .state "globals") (header.locals .metadata "info")).info, .objects⟩ (read calls locals))) at histories
  rw [sameText] at histories
  rcases histories with ⟨_, ⟨suffix⟩⟩ | ⟨_, body, ⟨suffix⟩⟩
  · exact suffix.typed initial objects completed
  · have next := body.domain completed valid initial.frame initial.metadata
    exact suffix.typed ⟨next.1, next.2⟩ objects completed

/-- Source-selected object calls discharge the suffix contract using the
entire incoming metadata table, including the protected initializer prefix. -/
theorem original_objects (reader : BooleanElaboration.Native.Reader) (completion : BodyFrame.CompletionReader)
    {text : Source} (valid : ValidText text) : ObjectDomain (unitReaders reader completion) text := by
  intro frame info framed typed positive
  exact ⟨objectStep_reader_frame reader valid frame framed info false positive,
    object_state_typed reader valid frame framed info typed.2.2.2.1 false positive⟩

end Silver.Packages.ProtectedObjects.PackageUnit
