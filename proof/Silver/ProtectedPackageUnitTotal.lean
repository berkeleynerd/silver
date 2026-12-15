module

public import Silver.ProtectedPackageUnit
public import Silver.ComposeAtomReading

@[expose] public section

namespace Silver.Packages.ProtectedObjects.PackageUnit
open Compose ApplicationNative ApplicationPackageProcedure ApplicationPackageBodies
open ApplicationPackageUnit.Native

set_option backward.dsimp.instances true

/-- The protected footer writes either the invalid cursor or the position of
its original closing semicolon. This bound does not assume successful callees. -/
theorem protected_cursor (reader : BodyFrame.CompletionReader) (text : Source)
    (outer : ParserState) (info : PackageBindings.Metadata) :
    (BodyFrame.readBodyWith reader text outer info).globals.position ≤ text.length + 1 := by
  have footer (result : CompletionResult) :
      (BodyFrame.finish text outer result).globals.position ≤ text.length + 1 := by
    dsimp only [BodyFrame.finish]
    split
    · exact Nat.zero_le _
    · exact fixedAfter_result_bound text _ ";" false (by decide)
  unfold BodyFrame.readBodyWith
  cases entered : BodyFrame.enter text outer info with
  | mk saved value =>
    cases value with
    | none => exact Nat.zero_le _
    | some inner =>
      dsimp only
      split
      · rename_i invalid
        rw [invalid]
        exact Nat.zero_le _
      · exact footer _

private def Bounded (text : Source) (locals : Locals) : Prop :=
  locals .source "text" = text ∧ (locals .state "globals").position ≤ text.length + 1

private theorem object_bounded (calls : UnitCalls) (text : Source)
    (objects : ∀ frame info, (calls.objectAt text frame info false).frame.position ≤ text.length + 1)
    (locals : Locals) (valid : Bounded text locals) : Bounded text (objectStep calls locals).locals := by
  refine ⟨(objectStep_preserves_text calls locals).trans valid.1, ?_⟩
  dsimp only [objectStep]
  split
  · exact valid.2
  · split
    · exact valid.2
    · change (calls.objectAt (locals .source "text") _ _ false).frame.position ≤ _
      rw [valid.1]
      exact objects _ _

private theorem object_total (calls : UnitCalls) (text : Source)
    (objects : ∀ frame info, (calls.objectAt text frame info false).frame.position ≤ text.length + 1)
    (locals : Locals) (valid : Bounded text locals) :
    ∃ result, objectLoop calls (text.length + 2) locals = some result ∧ Bounded text result.locals := by
  have preserve := object_bounded calls text objects
  obtain ⟨result, computed⟩ := whileLocals_total (test := objectTest calls)
    (body := fun current => some (objectStep calls current)) (Bounded text)
    (fun store => text.length + 1 - (store .state "globals").position)
    (fun store legal _ => ⟨objectStep calls store, rfl, fun continues => by
      have next := preserve store legal
      have progress := objectStep_progress calls store continues
      exact ⟨next, by have before := legal.2; have after := next.2; omega⟩⟩)
    valid (fuel := text.length + 2) (by omega)
  refine ⟨result, computed, ?_⟩
  exact (whileLocals_sound computed).preserves (Bounded text)
    (fun store outcome legal selected => by cases selected; exact preserve store legal) valid

private theorem routine_total (calls : UnitCalls) (text : Source)
    (completions : ∀ frame info, (calls.completionAt text frame info).globals.position ≤ text.length + 1)
    (locals : Locals) (valid : Bounded text locals) :
    ∃ result, routineLoop calls (text.length + 2) locals = some result := by
  apply whileLocals_total (valid := Bounded text)
    (measure := fun store => text.length + 1 - (store .state "globals").position)
  · intro store legal _
    refine ⟨routineStep calls store, rfl, fun continues => ?_⟩
    have next : Bounded text (routineStep calls store).locals := by
      refine ⟨(routineStep_preserves_text calls store).trans legal.1, ?_⟩
      change (calls.completionAt (store .source "text") _ _).globals.position ≤ _
      rw [legal.1]
      exact completions _ _
    have progress := routineStep_progress calls store continues
    exact ⟨next, by have before := legal.2; have after := next.2; omega⟩
  · exact valid
  · omega

theorem continuation_total (calls : UnitCalls) (text : Source) (locals : Locals)
    (same : locals .source "text" = text)
    (bound : (locals .state "globals").position ≤ text.length + 1)
    (objects : ∀ frame info, (calls.objectAt text frame info false).frame.position ≤ text.length + 1)
    (completions : ∀ frame info, (calls.completionAt text frame info).globals.position ≤ text.length + 1) :
    ∃ result, continueUnit calls (text.length + 2) locals = some result := by
  obtain ⟨objectsRead, found, bounded⟩ := object_total calls text objects locals ⟨same, bound⟩
  unfold continueUnit
  rw [found]
  simp only [Option.bind_some]
  by_cases halted : objectsRead.returned = true
  · exact ⟨objectsRead, by simp only [Outcome.bind, halted, ↓reduceIte]⟩
  · rw [Outcome.bind, ite_eq_right halted]
    obtain ⟨routinesRead, found⟩ := routine_total calls text completions objectsRead.locals bounded
    rw [found]
    simp only [Option.bind_some]
    by_cases returned : routinesRead.returned = true
    · exact ⟨routinesRead, by simp only [Outcome.bind, returned, ↓reduceIte]⟩
    · exact ⟨footerStep calls routinesRead.locals, by rw [Outcome.bind, ite_eq_right returned]⟩

private theorem entered_bound (calls : UnitCalls) (locals : Locals)
    (pragmas : ∀ position, calls.sparkPragmaAfter (locals .source "text") position ≤
      (locals .source "text").length + 1)
    (running : (prefixStep calls (initializedLocals calls locals)).returned = false) :
    ((prefixStep calls (initializedLocals calls locals)).locals .state "globals").position ≤
      (locals .source "text").length + 1 := by
  dsimp only [prefixStep] at running ⊢
  split at running
  · contradiction
  · rename_i named
    rw [ite_eq_right named]
    change calls.sparkPragmaAfter ((initializedLocals calls locals) .source "text") _ ≤ _
    rw [(initializedLocals_fields calls locals).1]
    exact pragmas _

private theorem protected_bound (calls : UnitCalls) (locals : Locals) (text : Source)
    (valid : Bounded text locals) : Bounded text (protectedStep calls locals).locals := by
  unfold protectedStep protectedResult
  split
  · exact ⟨valid.1, valid.1 ▸ protected_cursor _ _ _ _⟩
  · exact valid

/-- Both source routes terminate. The protected reader is itself total on
all inputs; only the ordinary callee cursor bounds are needed by the two
strict-progress loops in the enclosing native procedure. -/
theorem body_total (calls : UnitCalls) (locals : Locals)
    (pragmas : ∀ position, calls.sparkPragmaAfter (locals .source "text") position ≤
      (locals .source "text").length + 1)
    (objects : ∀ frame info, (calls.objectAt (locals .source "text") frame info false).frame.position ≤
      (locals .source "text").length + 1)
    (completions : ∀ frame info, (calls.completionAt (locals .source "text") frame info).globals.position ≤
      (locals .source "text").length + 1) :
    ∃ after, currentBody.eval (modelFunctions calls) (modelProcedures calls)
      ((locals .source "text").length + 2) locals = some after := by
  rw [body_equation]
  let text := locals .source "text"
  let header := prefixStep calls (initializedLocals calls locals)
  change ∃ after, (header.bind fun start => (protectedStep calls start).bind
    (continueUnit calls (text.length + 2))).map Outcome.locals = some after
  by_cases early : header.returned = true
  · exact ⟨header.locals, by simp only [Outcome.bind, early, ↓reduceIte, Option.map_some]⟩
  · have running := Bool.eq_false_iff.mpr early
    rw [Outcome.bind, ite_eq_right early]
    let inside := protectedStep calls header.locals
    change ∃ after, (inside.bind (continueUnit calls (text.length + 2))).map Outcome.locals = some after
    by_cases halted : inside.returned = true
    · exact ⟨inside.locals, by simp only [Outcome.bind, halted, ↓reduceIte, Option.map_some]⟩
    · have headerBound : Bounded text header.locals :=
        ⟨(prefixStep_stable calls (initializedLocals calls locals)).1.trans (initializedLocals_fields calls locals).1,
          entered_bound calls locals pragmas running⟩
      have next := protected_bound calls header.locals text headerBound
      obtain ⟨result, done⟩ := continuation_total calls text inside.locals next.1 next.2 objects completions
      exact ⟨result.locals, by rw [Outcome.bind, ite_eq_right halted, done]; rfl⟩

/-- The public outer adapter observes precisely the metadata and Accepted
flag written by the current native body. The fallback is unreachable when the
source-derived cursor contracts hold. -/
def read (calls : UnitCalls) (locals : Locals) : ApplicationAdmission.BodyResult :=
  ((currentBody.eval (modelFunctions calls) (modelProcedures calls)
    ((locals .source "text").length + 2) locals).map observed).getD ⟨locals .metadata "info", false⟩

theorem read_observed {calls : UnitCalls} {locals after : Locals}
    (executed : currentBody.eval (modelFunctions calls) (modelProcedures calls)
      ((locals .source "text").length + 2) locals = some after) : read calls locals = observed after := by
  rw [read, executed]
  rfl

end Silver.Packages.ProtectedObjects.PackageUnit
