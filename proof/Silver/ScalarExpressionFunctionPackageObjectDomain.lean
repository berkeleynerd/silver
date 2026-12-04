module

public import Silver.ScalarExpressionFunctionPackageUnitHistory
public import Silver.ApplicationPackageUnitObjectTypes

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageNames

set_option backward.dsimp.instances true
attribute [local irreducible] objectStep tokenAfter packageWord sparkPragmaAfter PackageBindings.sameName

private theorem append_state_typed {info : Metadata} (typed : info.Typed)
    (item : PackageBindings.StateDeclaration) (itemTyped : item.Typed) (space : info.states.length ≠ maxStates) :
    ({info with states := info.states ++ [item]} : Metadata).Typed := by
  rcases typed with ⟨name, bodyName, units, exports, states, routines, completed, parameters,
    exportTypes, stateTypes, routineTypes, parameterTypes⟩
  refine ⟨name, bodyName, units, exports, ?_, routines, completed, parameters, exportTypes, ?_, routineTypes, parameterTypes⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro value member
    rcases List.mem_append.mp member with prior | added
    · exact stateTypes value prior
    · obtain rfl := List.mem_singleton.mp added
      exact itemTyped

/-- The original package header preserves all imported parser components and
sets its two body-name cursors from bounded lexical readers. Its completion
callback is irrelevant until the later routine phase. -/
theorem unit_entry_domain {reader expression routines text exports info entry}
    (valid : ValidText text) (framed : ReaderFrame text exports) (typed : info.Typed)
    (entered : startUnit (mixedUnitCalls reader expression routines) text exports info = .continued entry) :
    ReaderFrame text entry.globals ∧ entry.info.Typed := by
  dsimp only [startUnit, mixedUnitCalls, unitReaders] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      have pragmaBound (position : Nat) : ValidCursor text (sparkPragmaAfter text position) := by
        unfold sparkPragmaAfter
        exact fixedAfter_result_bound text _ ";" false (by decide)
      refine ⟨framed.at_position (pragmaBound _), ?_⟩
      refine ⟨typed.1, ?_, typed.2.2⟩
      have word (position : Nat) (word : String) : ValidCursor text (packageWord text position word) := by
        change packageWord text position word ≤ text.length + 1
        unfold packageWord
        dsimp only
        split
        · exact model_name_valid text _
        · exact Nat.zero_le _
      have first := model_skip_valid text _ (word (packageWord text (info.units .packageBody).first "package") "body")
      have last := model_name_valid text (skipAt text (packageWord text (packageWord text (info.units .packageBody).first "package") "body"))
      unfold NameSpan.Typed
      exact ⟨Nat.le_trans first (Nat.add_le_add_right valid.2 1),
        Nat.le_trans last (Nat.add_le_add_right valid.2 1)⟩

theorem UnitHistory.entry_domain {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result)
    (valid : ValidText (sources.prefix .packageBody))
    (framed : ReaderFrame (sources.prefix .packageBody) specification.exports)
    (typed : specification.info.Typed) :
    ReaderFrame (sources.prefix .packageBody) history.entry.globals ∧ history.entry.info.Typed :=
  unit_entry_domain valid framed typed history.entered

/-- Every original private-state row establishes the next object's complete
reader frame and metadata representation, including an empty state list. -/
theorem object_history_domain {reader expression routines text before rows after}
    (history : StateObjects (mixedUnitCalls reader expression routines) text before rows after)
    (valid : ValidText text) (framed : ReaderFrame text before.globals) (typed : before.info.Typed) :
    ReaderFrame text after.globals ∧ after.info.Typed := by
  induction history with
  | finished => exact ⟨framed, typed⟩
  | @added row rest final phase selected capacity parsed advanced writable history ih =>
    have read : objectStep (modelObjectCalls reader) text row.before.globals row.before.info false = row.object := parsed
    have live : (objectStep (modelObjectCalls reader) text row.before.globals row.before.info false).frame.position ≠ 0 := by
      rw [read]
      omega
    have next := objectStep_reader_frame reader valid row.before.globals framed row.before.info false live
    have item := object_state_typed reader valid row.before.globals framed row.before.info typed.2.2.2.1 false live
    rw [read] at next item
    exact ih next (append_state_typed typed _ item capacity)

/-- Native domains at the first routine are derived from the original
specification frame and each accepted object, with no routine-safety premise. -/
theorem UnitHistory.routines_domain {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result)
    (valid : ValidText (sources.prefix .packageBody))
    (framed : ReaderFrame (sources.prefix .packageBody) specification.exports)
    (typed : specification.info.Typed) :
    ReaderFrame (sources.prefix .packageBody) history.routinesStart.globals ∧ history.routinesStart.info.Typed := by
  have entry := history.entry_domain valid framed typed
  exact object_history_domain history.declarations valid entry.1 entry.2

theorem UnitHistory.final_units {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result) :
    result.info.units = sources.units :=
  (source_outer_metadata (base := mixedUnitCalls reader expression routines) history.completions).1.trans history.initial_units

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
