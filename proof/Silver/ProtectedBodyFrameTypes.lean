module

public import Silver.ProtectedBodyCompletions
public import Silver.ApplicationPackageUnitEntryDomains
public import Silver.ApplicationPackageDeclarationsFormalDomains

@[expose] public section

namespace Silver.Packages.ProtectedObjects.BodyFrame
open Compose Compose.Expressions PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageNames
open ApplicationPackageFrames

private theorem state_at_typed {info : Metadata} (typed : info.Typed) (index : Nat) :
    (info.stateAt index).Typed := by
  rcases typed with ⟨_, _, _, _, _, _, _, _, _, states, _⟩
  unfold Metadata.stateAt
  simp only [List.getD_eq_getElem?_getD]
  cases selected : info.states[index - 1]? with
  | none => simp [StateDeclaration.Typed, NameSpan.Typed, Integer.Interval.empty_bounded]
  | some item => exact states item (List.mem_of_getElem? selected)

private theorem body_name_typed {info : Metadata} (typed : info.Typed) (name : NameSpan)
    (named : name.Typed) : ({info with protectedBodyName := name} : Metadata).Typed := by
  rcases typed with ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, _, rest⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, named, rest⟩

private theorem body_end_typed {info : Metadata} (typed : info.Typed) (name : NameSpan)
    (named : name.Typed) : ({info with protectedBodyEnd := name} : Metadata).Typed := by
  rcases typed with ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, _, rest⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, named, rest⟩

private theorem word_bound (text : Source) (position : Nat) (word : String) :
    ValidCursor text (packageWord text position word) := by
  unfold packageWord
  dsimp only
  split
  · exact model_name_valid text _
  · exact Nat.zero_le _

private theorem header_typed {text : Source} (valid : ValidText text) (position : Nat) :
    (headerName text position).Typed := by
  exact ⟨Nat.le_trans (model_skip_valid text _ (word_bound text _ "body"))
      (Nat.add_le_add_right valid.2 1),
    Nat.le_trans (model_name_valid text _) (Nat.add_le_add_right valid.2 1)⟩

private theorem footer_typed {text : Source} (valid : ValidText text) (position : Nat) :
    (footerName text position).Typed := by
  exact ⟨Nat.le_trans (model_skip_valid text _ (fixedAfter_result_bound text _ "end" true (by decide)))
      (Nat.add_le_add_right valid.2 1),
    Nat.le_trans (model_name_valid text _) (Nat.add_le_add_right valid.2 1)⟩

private theorem member_frame {text info before name after}
    (prior : ReaderFrame text before) (read : memberFrame text info before name = some after) :
    ReaderFrame text after := by
  obtain ⟨_, same, _, _, _, _⟩ := memberFrame_read read
  have positive : (hideOuter text before info name).position ≠ 0 := by
    unfold memberFrame at read
    split at read
    · contradiction
    · dsimp only at read
      split at read
      · contradiction
      · assumption
  rw [same]
  exact prior.hide_outer info name positive

private theorem append_types {frame : ParserState} (prior : StateType frame)
    (cell : PackageBindings.StateDeclaration) (typed : cell.Typed) : StateType (appendFormal frame cell.name (componentMark cell) .inputOutput) := by
  unfold appendFormal
  split
  · rename_i selected
    refine ⟨prior.context, prior.capacity, prior.namesCount, prior.names, ?_, ?_, prior.subtypeCount,
      prior.subtypes, prior.booleanCount, prior.firstParameter, prior.firstProcedureParameter⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · intro item member
      rcases List.mem_append.mp member with old | added
      · exact prior.scalars item old
      · obtain rfl := List.mem_singleton.mp added
        exact ⟨typed.2.2.1, typed.2.2.1⟩
  · split
    · rename_i selected
      refine ⟨prior.context, prior.capacity, prior.namesCount, prior.names, prior.scalarCount,
        prior.scalars, prior.subtypeCount, prior.subtypes, ?_, prior.firstParameter, prior.firstProcedureParameter⟩
      simp only [List.length_append, List.length_singleton]
      omega
    · exact ⟨prior.context, prior.capacity, prior.namesCount, prior.names, prior.scalarCount,
        prior.scalars, prior.subtypeCount, prior.subtypes, prior.booleanCount,
        prior.firstParameter, prior.firstProcedureParameter⟩

private theorem component_frame {text info before cell after}
    (prior : ReaderFrame text before) (typed : cell.Typed)
    (read : componentFrame text info before cell = some after) : ReaderFrame text after := by
  obtain ⟨inner, entered, appended⟩ := Option.bind_eq_some_iff.mp read
  have innerFrame := member_frame prior entered
  dsimp only at appended
  split at appended
  · contradiction
  · rename_i accepted
    cases Option.some.inj appended
    exact ⟨append_types innerFrame.typed cell typed, Classical.not_not.mp (not_or.mp accepted).2⟩

/-- The complete inner entry checks all names and scalar component types,
including arbitrary preceding package declarations and capacity rejection. -/
theorem Entry.domain {text outer info saved inner} (entry : Entry text outer info saved inner)
    (valid : ValidText text) (framed : ReaderFrame text outer) (typed : info.Typed) :
    ReaderFrame text inner ∧ saved.Typed := by
  have savedType : saved.Typed := by
    rw [entry.name]
    exact body_name_typed typed _ (header_typed valid _)
  have started : ReaderFrame text {outer with position := tokenAfter text (headerName text outer.position).after (.word "is")} :=
    framed.at_position (fixedAfter_result_bound text _ "is" true (by decide))
  obtain ⟨hidden, members, cells⟩ := entry.frames
  have members_preserve {before names after} (history : Frames (memberFrame text saved) before names after) :
      ReaderFrame text before → ReaderFrame text after := by
    induction history with
    | nil => exact id
    | cons read _ ih => intro ready; exact ih (member_frame ready read)
  have cells_preserve {before rows after} (history : Frames (componentFrame text saved) before rows after) :
      ReaderFrame text before → (∀ cell ∈ rows, cell.Typed) → ReaderFrame text after := by
    induction history with
    | nil => intro ready _; exact ready
    | cons read _ ih =>
      intro ready allTyped
      exact ih (component_frame ready (allTyped _ (by simp)) read)
        (fun item member => allTyped item (by simp [member]))
  have membersFrame := members_preserve members started
  have allTyped : ∀ cell ∈ componentRows saved, cell.Typed := by
    intro cell member
    obtain ⟨index, _, same⟩ := List.mem_map.mp member
    rw [← same]
    exact state_at_typed savedType index
  have cellsFrame := cells_preserve cells membersFrame allTyped
  exact ⟨cellsFrame, savedType⟩

/-- The complete callback contract is required only at original reached
reader frames. Its input metadata includes any initialized state prefix. -/
def CompletionDomain (reader : CompletionReader) (text : Source) : Prop :=
  ∀ frame info, ReaderFrame text frame → info.Typed →
    (reader text frame info).globals.position ≠ 0 →
      ReaderFrame text (reader text frame info).globals ∧ (reader text frame info).info.Typed

theorem Completions.domain {step text before info rows result}
    (history : Completions step text before info rows result)
    (calls : CompletionDomain step.read text)
    (framed : ReaderFrame text before) (typed : info.Typed)
    (positive : result.globals.position ≠ 0) : ReaderFrame text result.globals ∧ result.info.Typed := by
  induction history with
  | done => exact ⟨framed, typed⟩
  | rejected => exact False.elim (positive rfl)
  | @next before info rows result inside moved rest ih =>
    have next := calls before info framed typed (Nat.ne_of_gt (Nat.zero_lt_of_lt moved))
    exact ih next.1 next.2 positive

/-- Accepted Protected_Body_At preserves the outer binding frame and all
native metadata field types, through every operation and its actual footer. -/
theorem BodyRead.domain {step text outer info result}
    (body : BodyRead step text outer info result) (calls : CompletionDomain step.read text)
    (valid : ValidText text) (framed : ReaderFrame text outer) (typed : info.Typed) :
    ReaderFrame text result.globals ∧ result.info.Typed := by
  obtain ⟨saved, inner, rows, ended, entry, completed, positive, _, _, _, metadata, _, globals⟩ := body.source
  have initial := entry.domain valid framed typed
  have final := completed.domain calls initial.1 initial.2 positive
  constructor
  · rw [globals]
    exact framed.at_position (fixedAfter_result_bound text _ ";" false (by decide))
  · rw [metadata]
    exact body_end_typed final.2 _ (footer_typed valid _)

end Silver.Packages.ProtectedObjects.BodyFrame
