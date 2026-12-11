module

public import Silver.PredicateFunctionFlags
public import Silver.PredicateFlags
public import Silver.PredicateFormDeclarations

@[expose] public section

namespace Silver.Predicate
open Compose

private theorem after_context {text form tokens events final}
    (parsed : Sequence.TokensAt text form (.contextClauses :: tokens) initialState events final) :
    ∃ tailEvents, Sequence.TokensAt text form tokens
      {initialState with position := (Names.readContext text).after} tailEvents final := by
  cases parsed with
  | next first rest =>
    have stepEq : step text form .contextClauses initialState =
        {initialState with position := Names.contextAfter text form.hasArguments} := rfl
    have positive : Names.contextAfter text form.hasArguments ≠ 0 := by
      simpa only [← first.scanned, stepEq] using first.following
    have common : Names.contextAfter text form.hasArguments = (Names.readContext text).after := by
      unfold Names.contextAfter at positive ⊢
      dsimp only at positive ⊢
      split at positive
      · rename_i matched
        exact ite_eq_left matched
      · exact False.elim (positive rfl)
    rw [common] at stepEq
    exact ⟨_, (first.scanned.symm.trans stepEq) ▸ rest⟩

private theorem after_fixed {text form position spelling word tokens events final}
    (parsed : Sequence.TokensAt text form (.fixed spelling word :: tokens)
      {initialState with position} events final) :
    ∃ tailEvents, Sequence.TokensAt text form tokens
      {initialState with position := fixedAfter text position spelling word} tailEvents final := by
  cases parsed with
  | next first rest =>
    have stepEq : step text form (.fixed spelling word) {initialState with position} =
        {initialState with position := fixedAfter text position spelling word} := by
      rw [step, ite_eq_right first.positive]
    exact ⟨_, (first.scanned.symm.trans stepEq) ▸ rest⟩

/-- Both successful context readers return the same cursor, including when the
    argument package is imported but unused. The common fixed header leaves all
    name tables empty. Only the argument form can read the acquisition there. -/
private theorem distinct_headers {text directEvents argumentEvents directFinal argumentFinal}
    (plain : Sequence.TokensAt text Form.direct.helper Form.direct.prefix initialState directEvents directFinal)
    (acquiring : Sequence.TokensAt text Form.argument.helper Form.argument.prefix initialState argumentEvents argumentFinal) : False := by
  obtain ⟨_, plain⟩ := after_context plain
  obtain ⟨_, acquiring⟩ := after_context acquiring
  repeat
    obtain ⟨_, plain⟩ := after_fixed plain
    obtain ⟨_, acquiring⟩ := after_fixed acquiring
  cases plain with
  | next declarations _ =>
    cases acquiring with
    | next acquisition _ =>
      obtain ⟨_, ordinary, _⟩ := declarations.payload
      obtain ⟨_, argument, _⟩ := acquisition.payload
      exact acquisition_no_declarations (ScalarFunctions.Initializers.MainPhysical.Single.acquisition_source argument)
        (fixedAfter_result_bound text _ ";" false (by decide)) rfl rfl rfl ordinary

theorem form_reading_unique {source : Source} {first second : Form}
    {firstEvents secondEvents : List Event} {firstItems secondItems : List SourceStatement}
    (a : FormReading source first firstEvents firstItems)
    (b : FormReading source second secondEvents secondItems) : first = second := by
  cases first <;> cases second
  · rfl
  · exact False.elim (distinct_headers a.header b.header)
  · exact False.elim (distinct_headers b.header a.header)
  · rfl

theorem accepted_form_unique {source : Source} {first second : Form}
    (a : (formResult source first).state.position ≠ 0)
    (b : (formResult source second).state.position ≠ 0) : first = second := by
  obtain ⟨_, _, _, firstRead⟩ := form_reading_sound a
  obtain ⟨_, _, _, secondRead⟩ := form_reading_sound b
  exact form_reading_unique firstRead secondRead


theorem decoded_body {form events items scalars constants checks arrays booleans booleanChecks functions procedures program}
    (decoded : decodePrefix form events items scalars constants checks arrays booleans booleanChecks functions procedures = some program) :
    program.statements = lowerStatements items ∧ program.hasArguments = form.hasArguments := by
  unfold decodePrefix at decoded
  split at decoded <;> cases decoded
  all_goals exact ⟨rfl, rfl⟩

theorem any_form_flag {source : Source} {form : Form}
    (accepted : (formResult source form).state.position ≠ 0) (flag : Form → Bool) :
    (allForms.any fun candidate => formAccepts source candidate && flag candidate) = flag form := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨candidate, _, success, flagged⟩
    have same := accepted_form_unique (of_decide_eq_true success) accepted
    subst candidate
    exact flagged
  · intro flagged
    exact ⟨form, all_forms form, decide_eq_true accepted, flagged⟩

theorem meaning_selectors {source : Source} {program : Program}
    (meaning : SourceMeaning source program) :
    hasArguments source = program.hasArguments ∧
      hasAssignment source = program.assignmentFlag ∧
      hasOutput source = Flag.output.statements program.statements := by
  obtain ⟨form, events, items, _, _, _, _, domain, _, parsed, _, _, _, functions, procedures, callableTrace, decoded⟩ := meaning
  have accepted := form_reading_complete ⟨domain, events, items, parsed⟩
  have body := decoded_body decoded
  have functionsEq := decoded_functions decoded
  have proceduresEq := decoded_procedures decoded
  have flags := prefix_callable_flags callableTrace
  have absorbs : ((prefixScan source form).assigned || (prefixScan source form).state.assignedInFunctions) =
      (prefixScan source form).assigned := by rw [flags.1, flags.2]; exact Bool.or_self _
  refine ⟨(any_form_flag accepted Form.hasArguments).trans body.2.symm, ?_, ?_⟩
  · rw [hasAssignment, any_form_flag accepted, Program.assignmentFlag, body.1, functionsEq, proceduresEq, statements_lower_flags]
    have observed := form_flags domain parsed absorbs .assignment
    simpa only [Flag.scanObserve, flags.1, Bool.or_assoc, Bool.or_left_comm, Bool.or_comm] using observed
  · rw [hasOutput, any_form_flag accepted, body.1, statements_lower_flags]
    have observed := form_flags domain parsed absorbs .output
    simpa only [Flag.scanObserve, prefix_output, Bool.false_or] using observed

end Silver.Predicate
