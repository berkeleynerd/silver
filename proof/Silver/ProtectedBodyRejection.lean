module

public import Silver.ProtectedBodyCompletions

@[expose] public section

namespace Silver.Packages.ProtectedObjects.BodyFrame
open Compose PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageNames

private theorem Frames.position {α : Type} {step : ParserState → α → Option ParserState}
    (preserves : ∀ before item after, step before item = some after → after.position = before.position)
    {before items after} (walk : Frames step before items after) : after.position = before.position := by
  induction walk with
  | nil => rfl
  | cons first _ ih => exact ih.trans (preserves _ _ _ first)

theorem Entry.position {text outer info saved inner} (entry : Entry text outer info saved inner) :
    inner.position = tokenAfter text (headerName text outer.position).after (.word "is") := by
  obtain ⟨hidden, members, components⟩ := entry.frames
  exact (components.position (fun _ _ _ read => (componentFrame_read read).1)).trans
    (members.position (fun _ _ _ read => (memberFrame_read read).2.2.1))

def headerRejected (text : Source) (outer : ParserState) (info : Metadata) : Prop :=
  let name := headerName text outer.position
  tokenAfter text name.after (.word "is") = 0 ∨ sameName (metadataText text) name info.protectedObject ≠ true ∨
    info.protectedStateCount = 0 ∨ info.protectedStateCount ≠ info.states.length ∨
    info.protectedRoutineCount = 0 ∨ info.protectedRoutineCount > info.routines.length ∨ info.completed ≠ 0

def namedInfo (text : Source) (outer : ParserState) (info : Metadata) : Metadata :=
  {info with protectedBodyName := headerName text outer.position}

def enteredFrame (text : Source) (outer : ParserState) : ParserState :=
  {outer with position := tokenAfter text (headerName text outer.position).after (.word "is")}

/-- Early rejection precedes the write to Protected_Body_Name. Either later
frame-construction failure preserves that write, even though Outer is invalid. -/
inductive EntryFailure (text : Source) (outer : ParserState) (info : Metadata) : Metadata → Prop
  | header (failed : headerRejected text outer info) : EntryFailure text outer info info
  | member (matched : ¬ headerRejected text outer info)
      (failed : let saved := namedInfo text outer info
        (memberNames saved).foldlM (memberFrame text saved) (enteredFrame text outer) = none) :
      EntryFailure text outer info (namedInfo text outer info)
  | component (matched : ¬ headerRejected text outer info) (hidden : ParserState)
      (members : let saved := namedInfo text outer info
        (memberNames saved).foldlM (memberFrame text saved) (enteredFrame text outer) = some hidden)
      (failed : let saved := namedInfo text outer info
        (componentRows saved).foldlM (componentFrame text saved) hidden = none) :
      EntryFailure text outer info (namedInfo text outer info)

theorem enter_rejection {text outer info saved} (read : enter text outer info = (saved, none)) :
    EntryFailure text outer info saved := by
  dsimp only [enter] at read
  split at read
  · rename_i failed
    cases (Prod.mk.inj read).1
    exact .header failed
  · rename_i matched
    obtain ⟨updated, rejected⟩ := Prod.mk.inj read
    subst saved
    let named := namedInfo text outer info
    let members := (memberNames named).foldlM (memberFrame text named) (enteredFrame text outer)
    change members.bind (fun hidden => (componentRows named).foldlM (componentFrame text named) hidden) = none at rejected
    cases reached : members with
    | none => exact .member matched reached
    | some hidden =>
      rw [reached] at rejected
      exact .component matched hidden reached rejected

/-- Earlier operations advanced normally. The last package completion failed
or stalled, and its in-out metadata is still observable by the package unit. -/
inductive Stalled (step : Step) (text : Source) : ParserState → Metadata → ParserState → Metadata → Prop
  | here (frame info) (pending : info.completed < info.protectedRoutineCount)
      (stalled : (step.read text frame info).globals.position ≤ frame.position) :
      Stalled step text frame info frame info
  | later {frame info stopped last} (pending : info.completed < info.protectedRoutineCount)
      (advanced : frame.position < (step.read text frame info).globals.position)
      (rest : Stalled step text (step.read text frame info).globals (step.read text frame info).info stopped last) :
      Stalled step text frame info stopped last

theorem Completions.failed {step text frame info rows final} (history : Completions step text frame info rows final)
    (initial : frame.position ≠ 0) (failed : final.globals.position = 0) :
    ∃ stopped last, Stalled step text frame info stopped last ∧ final = completionFailed (step.read text stopped last).info := by
  induction history with
  | done => exact False.elim (initial failed)
  | rejected frame info pending stalled => exact ⟨frame, info, .here frame info pending stalled, rfl⟩
  | next pending advanced _ ih =>
    obtain ⟨stopped, last, stalled, result⟩ := ih (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)) failed
    exact ⟨stopped, last, .later pending advanced stalled, result⟩

/-- A failed private-frame entry can retain the matched protected body name.
A failed operation retains its own partial signature/completion metadata.
A bad footer retains the just-scanned end name. -/
inductive Rejection (step : Step) (text : Source) (outer : ParserState) (info : Metadata) : Metadata → Prop
  | entry {saved} (failed : EntryFailure text outer info saved) : Rejection step text outer info saved
  | operation {saved inner stopped last} (entered : Entry text outer info saved inner)
      (stalled : Stalled step text inner saved stopped last) :
      Rejection step text outer info (step.read text stopped last).info
  | footer {saved inner rows ended} (entered : Entry text outer info saved inner)
      (completed : Completions step text inner saved rows ended) (live : ended.globals.position ≠ 0)
      (bad : let name := footerName text ended.globals.position
        tokenAfter text name.after (.symbol ";") ≤ outer.position ∨
          sameName (metadataText text) ended.info.protectedObject name ≠ true) :
      Rejection step text outer info {ended.info with protectedBodyEnd := footerName text ended.globals.position}

theorem readBody_rejection {step text outer info result} (read : readBody step text outer info = result)
    (failed : result.globals.position = 0) :
    result.globals = invalidState ∧ Rejection step text outer info result.info := by
  subst result
  unfold readBody readBodyWith at failed ⊢
  cases parsed : enter text outer info with
  | mk saved value =>
    cases value with
    | none => exact ⟨rfl, .entry (enter_rejection parsed)⟩
    | some inner =>
      simp only [parsed] at failed ⊢
      let ended := complete step text (saved.protectedRoutineCount - saved.completed) inner saved
      change (if ended.globals.position = 0 then ended else finish text outer ended).globals.position = 0 at failed
      let returned := if ended.globals.position = 0 then ended else finish text outer ended
      change returned.globals = invalidState ∧ Rejection step text outer info returned.info
      dsimp only [returned]
      have entry := enter_iff.mp parsed
      obtain ⟨rows, history⟩ := complete_loop step text _ inner saved rfl
      by_cases stalled : ended.globals.position = 0
      · rw [ite_eq_left stalled]
        have initial : inner.position ≠ 0 := by rw [entry.position]; exact entry.starts
        obtain ⟨frame, last, stopped, equal⟩ := history.failed initial stalled
        change ended = completionFailed (step.read text frame last).info at equal
        rw [equal]
        exact ⟨rfl, .operation entry stopped⟩
      · rw [ite_eq_right stalled] at failed ⊢
        let name := footerName text ended.globals.position
        let after := tokenAfter text name.after (.symbol ";")
        let bad := after ≤ outer.position ∨ sameName (metadataText text) ended.info.protectedObject name ≠ true
        let updated := {ended.info with protectedBodyEnd := name}
        have closing : finish text outer ended =
            (if bad then completionFailed updated else ⟨{outer with position := after}, updated⟩) := rfl
        rw [closing] at failed ⊢
        by_cases rejected : bad
        · rw [ite_eq_left rejected]
          exact ⟨rfl, .footer entry history stalled rejected⟩
        · rw [ite_eq_right rejected] at failed
          exact False.elim ((not_or.mp rejected).1 (show after ≤ outer.position by
            change after = 0 at failed
            rw [failed]
            exact Nat.zero_le _))

end Silver.Packages.ProtectedObjects.BodyFrame
