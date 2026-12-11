module

public import Silver.ProtectedBodyFrame
public import Silver.ApplicationPackageBodiesCompletion

@[expose] public section

namespace Silver.Packages.ProtectedObjects.BodyFrame
open Compose PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageNames

/-- The loop uses only the successful completion's one-row update and its
preservation of the specification's operation count. -/
abbrev CompletionReader := Source → ParserState → Metadata → CompletionResult

structure Step where
  read : CompletionReader
  advances : ∀ text frame info, (read text frame info).globals.position ≠ 0 →
    (read text frame info).info.completed = info.completed + 1 ∧
    (read text frame info).info.protectedRoutineCount = info.protectedRoutineCount

/-- Every accepted completion adds exactly one row. The original loop count
therefore gives an exact terminating implementation even for malformed source
whose partial metadata must be returned after a failed completion. -/
def completeWith (reader : CompletionReader) (text : Source) :
    Nat → ParserState → Metadata → CompletionResult
  | 0, frame, info => ⟨frame, info⟩
  | remaining + 1, frame, info =>
    let next := reader text frame info
    if next.globals.position ≤ frame.position then completionFailed next.info
    else completeWith reader text remaining next.globals next.info

abbrev complete (step : Step) := completeWith step.read

structure OperationRow where
  before : ParserState
  info : Metadata
  result : CompletionResult

/-- This is the unbounded while-loop as written in Protected_Body_At. A
retained entry records which actual bytes and incoming completion table the
package reader consumed. A failing iteration preserves its metadata effects. -/
inductive Completions (step : Step) (text : Source) :
    ParserState → Metadata → List OperationRow → CompletionResult → Prop
  | done (inner info) (stop : info.protectedRoutineCount ≤ info.completed) :
      Completions step text inner info [] ⟨inner, info⟩
  | rejected (inner info) (inside : info.completed < info.protectedRoutineCount)
      (stalled : (step.read text inner info).globals.position ≤ inner.position) :
      Completions step text inner info [] (completionFailed (step.read text inner info).info)
  | next {inner info rows final} (inside : info.completed < info.protectedRoutineCount)
      (moved : inner.position < (step.read text inner info).globals.position)
      (later : let next := step.read text inner info
        Completions step text next.globals next.info rows final) :
      Completions step text inner info (⟨inner, info, step.read text inner info⟩ :: rows) final

theorem complete_loop (step : Step) (text : Source)
    (remaining : Nat) (inner : ParserState) (info : Metadata) (count : remaining = info.protectedRoutineCount - info.completed) :
    ∃ rows, Completions step text inner info rows (complete step text remaining inner info) := by
  induction remaining generalizing inner info with
  | zero => exact ⟨[], .done inner info (by omega)⟩
  | succ remaining ih =>
    simp only [complete, completeWith]
    split
    · rename_i stalled
      exact ⟨[], .rejected inner info (by omega) stalled⟩
    · rename_i ahead
      let next := step.read text inner info
      have moved : inner.position < next.globals.position := Nat.lt_of_not_ge ahead
      have live : next.globals.position ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) moved)
      have progress : next.info.completed = info.completed + 1 := (step.advances _ _ _ live).1
      have constant : next.info.protectedRoutineCount = info.protectedRoutineCount := (step.advances _ _ _ live).2
      obtain ⟨rows, tail⟩ := ih next.globals next.info (by omega)
      exact ⟨_, .next (by omega) moved tail⟩

theorem Completions.accepted {step text inner info rows final}
    (history : Completions step text inner info rows final) (present : final.globals.position ≠ 0) :
    info.completed ≤ info.protectedRoutineCount →
      final.info.completed = info.protectedRoutineCount ∧ rows.length = info.protectedRoutineCount - info.completed ∧
      ∀ row ∈ rows, row.info.completed < row.info.protectedRoutineCount ∧
        row.result = step.read text row.before row.info ∧ row.before.position < row.result.globals.position ∧
        row.result.info.completed = row.info.completed + 1 := by
  intro initial
  induction history with
  | done _ _ stop =>
    dsimp only
    exact ⟨Nat.le_antisymm initial stop, by simp [Nat.le_antisymm initial stop], by simp⟩
  | rejected => exact False.elim (present rfl)
  | @next inner info rows final inside moved tail ih =>
    have live : (step.read text inner info).globals.position ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) moved)
    have progress := (step.advances _ _ _ live).1
    have constant := (step.advances _ _ _ live).2
    obtain ⟨ended, length, later⟩ := ih present (by omega)
    refine ⟨ended.trans constant, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · intro row member
      rcases List.mem_cons.mp member with rfl | old
      · exact ⟨inside, rfl, moved, progress⟩
      · exact later row old

def finish (text : Source) (outer : ParserState) (result : CompletionResult) : CompletionResult :=
  let name := footerName text result.globals.position
  let info := {result.info with protectedBodyEnd := name}
  let after := tokenAfter text name.after (.symbol ";")
  if after ≤ outer.position ∨ sameName (metadataText text) info.protectedObject name ≠ true then completionFailed info
  else ⟨{outer with position := after}, info⟩

def readBodyWith (reader : CompletionReader) (text : Source)
    (outer : ParserState) (info : Metadata) : CompletionResult :=
  match enter text outer info with
  | (updated, none) => completionFailed updated
  | (updated, some inner) =>
    let result := completeWith reader text (updated.protectedRoutineCount - updated.completed) inner updated
    if result.globals.position = 0 then result else finish text outer result

abbrev readBody (step : Step) := readBodyWith step.read

structure BodyRead (step : Step) (text : Source)
    (outer : ParserState) (info : Metadata) (result : CompletionResult) : Prop where
  source : ∃ saved inner rows ended, Entry text outer info saved inner ∧
    Completions step text inner saved rows ended ∧ ended.globals.position ≠ 0 ∧
    ended.info.completed = info.protectedRoutineCount ∧ rows.length = info.protectedRoutineCount ∧
    sameName (metadataText text) ended.info.protectedObject (footerName text ended.globals.position) = true ∧
    result.info = {ended.info with protectedBodyEnd := footerName text ended.globals.position} ∧
    let consumed := tokenAfter text (footerName text ended.globals.position).after (.symbol ";")
    outer.position < consumed ∧ result.globals = {outer with position := consumed}

theorem readBody_source {step text outer info result}
    (read : readBody step text outer info = result) (accepted : result.globals.position ≠ 0) :
    BodyRead step text outer info result := by
  subst result
  unfold readBody readBodyWith at accepted ⊢
  cases parsed : enter text outer info with
  | mk saved value =>
    cases value with
    | none => simp [parsed, completionFailed, invalidState] at accepted
    | some inner =>
      simp only [parsed] at accepted ⊢
      let ended := complete step text (saved.protectedRoutineCount - saved.completed) inner saved
      change (if ended.globals.position = 0 then ended else finish text outer ended).globals.position ≠ 0 at accepted
      change BodyRead step text outer info (if ended.globals.position = 0 then ended else finish text outer ended)
      by_cases invalid : ended.globals.position = 0
      · rw [ite_eq_left invalid] at accepted
        exact False.elim (accepted invalid)
      · rw [ite_eq_right invalid] at accepted ⊢
        have entry := enter_iff.mp parsed
        obtain ⟨rows, history⟩ := complete_loop step text _ inner saved rfl
        have count : saved.protectedRoutineCount = info.protectedRoutineCount := entry.name ▸ rfl
        have zero : saved.completed = 0 := entry.name ▸ entry.empty
        have properties := history.accepted invalid (by omega)
        let name := footerName text ended.globals.position
        let after := tokenAfter text name.after (.symbol ";")
        let updated := {ended.info with protectedBodyEnd := name}
        let bad := after ≤ outer.position ∨ sameName (metadataText text) ended.info.protectedObject name ≠ true
        have closing : finish text outer ended =
            (if bad then completionFailed updated else ⟨{outer with position := after}, updated⟩) := rfl
        rw [closing] at accepted ⊢
        by_cases rejected : bad
        · rw [ite_eq_left rejected] at accepted
          exact False.elim (accepted rfl)
        · rw [ite_eq_right rejected]
          have allowed := not_or.mp rejected
          exact ⟨saved, inner, rows, ended, entry, history, invalid, properties.1.trans count,
            by simpa only [zero, Nat.sub_zero, count] using properties.2.1,
            Classical.not_not.mp allowed.2, rfl, Nat.lt_of_not_ge allowed.1, rfl⟩

end Silver.Packages.ProtectedObjects.BodyFrame
