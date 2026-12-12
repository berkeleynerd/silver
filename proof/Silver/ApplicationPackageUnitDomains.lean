module

public import Silver.ApplicationPackageUnitEntryDomains
public import Silver.ApplicationPackageCompletionMetadata
public import Silver.ApplicationPackageUnitImports

@[expose] public section

namespace Silver.ApplicationPackageBodies
open Compose Compose.Expressions ApplicationPackageDeclarations ApplicationPackageNames PackageBindings

set_option backward.dsimp.instances true

attribute [local irreducible] Names.readContext objectStep readCompletion tokenAfter packageWord sparkPragmaAfter PackageBindings.sameName

/-- Successful Completion changes only the global cursor. The returned
metadata may include completed routines and preserves every native subtype. -/
theorem completion_reader_frame (reader : BooleanElaboration.Native.Reader) (calls : CompletionCalls)
    {text : Source} (globals : ParserState) (framed : ReaderFrame text globals) (info : Metadata)
    (present : (readCompletion reader calls text globals info).globals.position ≠ 0) :
    ReaderFrame text (readCompletion reader calls text globals info).globals := by
  obtain ⟨frames⟩ := packageCompletionFuel_frames (readCompletion_eq reader calls text globals info) present
  have fields := completionBody_globals frames.executed present
  rw [fields.1]
  exact framed.at_position (readCompletion_bound reader calls text globals info)

/-- Every continued original Unit step supplies the next helper's actual
reader precondition and native component subtypes. -/
theorem unit_step_domain (library : ApplicationPackageCompletion.Library)
    (reader : BooleanElaboration.Native.Reader) {text : Source} (valid : ValidText text)
    {state next : UnitState} (domain : UnitDomain text state)
    (continued : unitStep (bodyReaders reader (ApplicationPackageCompletion.LeafLibraries.model (library.calls reader)))
      text state = .continued next) : UnitDomain text next := by
  cases phase : state.phase with
  | objects =>
    dsimp +instances only [unitStep, bodyReaders, unitReaders] at continued
    simp only [phase] at continued
    by_cases declaration : tokenAfter text state.globals.position (.word "function") = 0 ∧
        tokenAfter text state.globals.position (.word "procedure") = 0 ∧
        tokenAfter text state.globals.position (.word "end") = 0
    · rw [ite_eq_left declaration] at continued
      by_cases full : state.info.states.length = maxStates
      · rw [ite_eq_left full] at continued
        contradiction
      · rw [ite_eq_right full] at continued
        let out := objectStep (modelObjectCalls reader) text state.globals state.info false
        change (if out.frame.position ≤ state.globals.position ∨ out.constantObject = true then _ else _) = _ at continued
        by_cases rejected : out.frame.position ≤ state.globals.position ∨ out.constantObject = true
        · rw [ite_eq_left rejected] at continued
          contradiction
        · rw [ite_eq_right rejected] at continued
          have live : out.frame.position ≠ 0 := by omega
          cases continued
          refine ⟨objectStep_reader_frame reader valid state.globals domain.frame state.info false live, ?_⟩
          apply append_state_typed domain.metadata _ _ full
          exact object_state_typed reader valid state.globals domain.frame state.info
            domain.metadata.2.2.2.1 false live
    · rw [ite_eq_right declaration] at continued
      cases continued
      exact ⟨domain.frame, domain.metadata⟩
  | routines =>
    dsimp +instances only [unitStep, bodyReaders, unitReaders] at continued
    simp only [phase] at continued
    by_cases more : state.info.completed < state.info.routines.length
    · rw [ite_eq_left more] at continued
      let out := readCompletion reader (ApplicationPackageCompletion.LeafLibraries.model (library.calls reader))
        text state.globals state.info
      change (if out.globals.position ≤ state.globals.position then _ else _) = _ at continued
      by_cases stopped : out.globals.position ≤ state.globals.position
      · rw [ite_eq_left stopped] at continued
        contradiction
      · rw [ite_eq_right stopped] at continued
        have live : out.globals.position ≠ 0 := by omega
        cases continued
        exact ⟨completion_reader_frame reader _ state.globals domain.frame state.info live,
          library.completion_read_typed reader valid state.globals domain.frame state.info domain.metadata⟩
    · rw [ite_eq_right more] at continued
      cases continued
      exact ⟨domain.frame, domain.metadata⟩
  | footer => simp only [unitStep, phase, reduceCtorEq] at continued

end Silver.ApplicationPackageBodies
