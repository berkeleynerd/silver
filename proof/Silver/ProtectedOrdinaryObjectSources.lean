module

public import Silver.ProtectedOrdinaryRoutineSources
public import Silver.ProtectedRoutinePrefixHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Compose.Expressions PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageFrameLayout ApplicationPackageObjectRows ApplicationPackageInitializers
open ActionSource

/-- A represented object suffix remains represented at every accepted row,
including when its initial metadata already contains protected components. -/
theorem object_domains {calls text before rows after}
    (history : StateObjects calls text before rows after)
    (objects : PackageUnit.ObjectDomain calls text)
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

theorem object_names {reader : BooleanElaboration.Native.Reader} {calls : UnitCalls}
    {text before rows after}
    (history : StateObjects calls text before rows after)
    (original : ∀ row ∈ rows, calls.objectAt text row.before.globals row.before.info false =
      objectStep (modelObjectCalls reader) text row.before.globals row.before.info false)
    (initial : StateFrame before.info.states before.globals)
    (names : OrdinaryState.StateNames text before.info.states) :
    OrdinaryState.StateNames text after.info.states := by
  induction history with
  | finished => exact names
  | @added row following final phase selected capacity parsed advanced writable rest ih =>
    have object := (original row List.mem_cons_self).symm.trans parsed
    have present : row.object.frame.position ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
    exact ih (fun seen member => original seen (List.mem_cons_of_mem _ member))
      (initial.after_state object present writable) (names.after_state initial object present)

/-- The complete source object loop extends the exact component table and
keeps only visible constants and state-origin rows. Spelling may repeat across
the hidden protected scope; defining source spans remain ordered and unique. -/
theorem object_frame_sources {reader : BooleanElaboration.Native.Reader} {calls : UnitCalls}
    {constants text before rows after}
    (history : StateObjects calls text before rows after)
    (original : ∀ row ∈ rows, calls.objectAt text row.before.globals row.before.info false =
      objectStep (modelObjectCalls reader) text row.before.globals row.before.info false)
    (initial : FrameSource constants before.info.states before.globals)
    (names : OrdinaryState.StateNames text before.info.states) :
    FrameSource constants after.info.states after.globals ∧ OrdinaryState.StateNames text after.info.states := by
  exact ⟨⟨stateHistory_fields history original initial.source,
    ApplicationPackageInitializers.StateObjects.scalar_origins history original initial.origins,
    ApplicationPackageRoutineClosedFrames.stateHistory_tables history original initial.tables⟩,
    object_names history original initial.source names⟩

end Silver.Packages.ProtectedObjects.OrdinarySource
