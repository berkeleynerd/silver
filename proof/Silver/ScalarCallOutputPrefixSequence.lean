module

public import Silver.ScalarCallOutputPrefix

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
open Predicate Compose PackageBindings

theorem StepAt.position {file readFrame frame formal count catalog bodies lengths input final}
    (source : StepAt file readFrame frame formal count catalog bodies lengths input final) :
    final.position = fixedAfter file.prefixBytes input.after ";" false := by
  have fields := appendProcedureParameter_fields _ formal (source.installed ▸ source.accepted)
  rw [← source.installed] at fields
  exact congrArg ParserState.position fields

theorem StepAt.fields {file readFrame frame formal count catalog bodies lengths input final}
    (source : StepAt file readFrame frame formal count catalog bodies lengths input final) :
    ProcedurePrefixFields frame final := by
  have fields := appendProcedureParameter_fields _ formal (source.installed ▸ source.accepted)
  rw [← source.installed] at fields
  change final = {frame with
    position := final.position
    scalarNames := final.scalarNames
    booleanNames := final.booleanNames
    arrayNames := {frame.arrayNames with names := final.arrayNames.names}}
  rw [source.position]
  exact fields

theorem StepAt.complete {file readFrame frame formal count catalog bodies lengths input final}
    (source : StepAt file readFrame frame formal count catalog bodies lengths input final) :
    nativeStep file readFrame frame formal count catalog bodies lengths = final := by
  rw [nativeStep_projection, source.read]
  change finish file.prefixBytes frame formal
    (NativeInput.parsedResult ⟨procedurePrefixContext readFrame count, catalog, none⟩ input) = final
  have allowed : guards.any (Guard.eval file.prefixBytes frame formal (NativeInput.parsedResult
      ⟨procedurePrefixContext readFrame count, catalog, none⟩ input)) = false := by
    simp [guards, Guard.eval, NativeInput.parsedResult, source.namePositive,
      Nat.not_le_of_gt source.nameAdvances, source.nameMatches, source.valuePositive, Nat.not_le_of_gt source.advances]
  rw [finish, allowed]
  exact source.installed.symm

theorem StepAt.input_started {file readFrame frame formal count catalog bodies lengths input final}
    (source : StepAt file readFrame frame formal count catalog bodies lengths input final)
    (bounded : frame.position ≤ file.prefixBytes.length + 1) :
    frame.position < inputStart file.prefixBytes frame := by
  have positive : inputStart file.prefixBytes frame ≠ 0 := by
    intro zero
    have read := source.read
    dsimp only [readInput, NativeInput.readAt] at read
    simp only [readReachedInput, zero, ↓reduceIte, reduceCtorEq] at read
  have skip := skipAt_advances file.prefixBytes frame.position bounded source.namePositive
  have assignment := Expressions.model_fixed_advances file.prefixBytes _ ":=" false
    (Expressions.model_name_valid _ _) (by decide) positive
  exact Nat.lt_trans (Nat.lt_of_le_of_lt skip source.nameAdvances) assignment

structure Row where
  frame : ParserState
  formal : ProcedureBindings.Formal
  input : ParsedInput ReadExpression

/-- The fixed declaration window supplies the loop's formal order. The native
step preserves that window; the read frame is never replaced by an output frame. -/
noncomputable def run (file : OriginalFile) (readFrame : ParserState) (count : Nat)
    (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    List ProcedureBindings.Formal → ParserState → ParserState
  | formals, frame =>
    if frame.position = 0 then invalidState else
      match formals with
      | [] => frame
      | formal :: rest =>
        if formal.mode ≠ .output then run file readFrame count catalog bodies lengths rest frame
        else run file readFrame count catalog bodies lengths rest
          (nativeStep file readFrame frame formal count catalog bodies lengths)

def formalWindow (frame : ParserState) : List ProcedureBindings.Formal :=
  (List.range' (procedureFormalStart frame)
    (frame.procedures.parameters.length + 1 - procedureFormalStart frame)).map
      (ProcedureBindings.parameter frame.procedures)

theorem formalWindow_bare (frame : ParserState) (bare : frame.firstProcedureParameter = 0) :
    formalWindow frame = [] := by
  simp [formalWindow, procedureFormalStart, bare]

inductive SourceAt (file : OriginalFile) (readFrame : ParserState) (count : Nat)
    (catalog : Visibility.Catalog) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    List ProcedureBindings.Formal → ParserState → List Row → ParserState → Prop
  | done {frame} : frame.position ≠ 0 → SourceAt file readFrame count catalog bodies lengths [] frame [] frame
  | skip {formal rest frame rows final} : frame.position ≠ 0 → formal.mode ≠ .output →
      SourceAt file readFrame count catalog bodies lengths rest frame rows final →
      SourceAt file readFrame count catalog bodies lengths (formal :: rest) frame rows final
  | output {formal rest frame input next rows final} : frame.position ≠ 0 → formal.mode = .output →
      StepAt file readFrame frame formal count catalog bodies lengths input next →
      SourceAt file readFrame count catalog bodies lengths rest next rows final →
      SourceAt file readFrame count catalog bodies lengths (formal :: rest) frame (⟨frame, formal, input⟩ :: rows) final

theorem SourceAt.bare {file : OriginalFile} {frame : ParserState} {count catalog bodies lengths} (present : frame.position ≠ 0)
    (zero : frame.firstProcedureParameter = 0) :
    SourceAt file frame count catalog bodies lengths (formalWindow frame) frame [] frame := by
  rw [formalWindow_bare frame zero]
  exact .done present

theorem run_source {file readFrame count catalog bodies lengths formals frame}
    (accepted : (run file readFrame count catalog bodies lengths formals frame).position ≠ 0) :
    ∃ rows, SourceAt file readFrame count catalog bodies lengths formals frame rows
      (run file readFrame count catalog bodies lengths formals frame) := by
  induction formals generalizing frame with
  | nil =>
    have present : frame.position ≠ 0 := by
      intro zero
      rw [run, ite_eq_left zero] at accepted
      contradiction
    rw [run, ite_eq_right present]
    exact ⟨[], .done present⟩
  | cons formal rest ih =>
    have present : frame.position ≠ 0 := by
      intro zero
      rw [run, ite_eq_left zero] at accepted
      contradiction
    by_cases input : formal.mode ≠ .output
    · rw [run, ite_eq_right present, ite_eq_left input] at accepted ⊢
      obtain ⟨rows, source⟩ := ih accepted
      exact ⟨rows, .skip present input source⟩
    · rw [run, ite_eq_right present, ite_eq_right input] at accepted ⊢
      have nextPositive : (nativeStep file readFrame frame formal count catalog bodies lengths).position ≠ 0 := by
        intro zero
        rw [run.eq_def] at accepted
        dsimp only at accepted
        rw [ite_eq_left zero] at accepted
        contradiction
      obtain ⟨parsed, step⟩ := nativeStep_source nextPositive
      obtain ⟨rows, source⟩ := ih accepted
      exact ⟨_, .output present (Classical.not_not.mp input) step source⟩

theorem SourceAt.complete {file readFrame count catalog bodies lengths formals frame rows final}
    (source : SourceAt file readFrame count catalog bodies lengths formals frame rows final) :
    run file readFrame count catalog bodies lengths formals frame = final := by
  induction source with
  | done present => rw [run, ite_eq_right present]
  | skip present input _ ih => rw [run, ite_eq_right present, ite_eq_left input]; exact ih
  | output present output step _ ih =>
    rw [run, ite_eq_right present, ite_eq_right (not_not_intro output), step.complete]
    exact ih

/-- The retained inputs follow exactly the output formals, in the original
formal order; skipped in/in-out formals contribute no output initializer. -/
theorem SourceAt.output_formals {file readFrame count catalog bodies lengths formals frame rows final}
    (source : SourceAt file readFrame count catalog bodies lengths formals frame rows final) :
    rows.map Row.formal = formals.filter (fun formal => formal.mode == .output) := by
  induction source with
  | done => rfl
  | skip _ input _ ih => simp only [List.filter_cons, beq_eq_false_iff_ne.mpr input, Bool.false_eq_true, ↓reduceIte]; exact ih
  | output _ output _ _ ih => simp only [List.map_cons, List.filter_cons, output, beq_self_eq_true, ↓reduceIte, ih]

theorem SourceAt.fields {file readFrame count catalog bodies lengths formals frame rows final}
    (source : SourceAt file readFrame count catalog bodies lengths formals frame rows final) :
    ProcedurePrefixFields frame final := by
  induction source with
  | done => rfl
  | skip _ _ _ ih => exact ih
  | output _ _ step _ ih => exact step.fields.trans ih

theorem SourceAt.checks {file readFrame count catalog bodies lengths formals frame rows final}
    (source : SourceAt file readFrame count catalog bodies lengths formals frame rows final)
    (readers : let ctx := procedurePrefixContext readFrame count
      (reachedSource file ctx catalog ⟨0, 0⟩ (fun facts => ctx.flow facts) bodies lengths).Valid ctx (fun facts => ctx.flow facts) bodies)
    (started : file.first ≤ frame.position) (bounded : frame.position ≤ file.prefixBytes.length + 1)
    (compatible : let ctx := procedurePrefixContext readFrame count
      ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount (procedurePrefixFacts readFrame count))
    (within : (procedurePrefixFacts readFrame count).path.Bounded)
    (arrays : (procedurePrefixContext readFrame count).ArraysReady file.prefixBytes) :
    let ctx := procedurePrefixContext readFrame count
    let flow := ctx.flow (procedurePrefixFacts readFrame count)
    ∀ row ∈ rows, row.formal.mode = .output ∧
      PayloadFacts file (callerAt ctx) (inputStart file.prefixBytes row.frame) row.input ∧
      row.input.value.term.check (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) row.input.value.nested bodies)
        flow (formalType (procedurePrefixFormal row.formal) ctx.arrayTypes) = true ∧
      discharged (NativeInput.obligations row.input (callerAt ctx) bodies flow
        (formalType (procedurePrefixFormal row.formal) ctx.arrayTypes)) = true := by
  induction source with
  | done => simp
  | skip _ _ _ ih => exact ih started bounded
  | output _ output step _ ih =>
    have nextFirst := Nat.le_trans started (Nat.le_of_lt (step.position ▸ step.advances))
    have nextBound := step.position.symm ▸ fixedAfter_result_bound file.prefixBytes _ ";" false (by decide)
    have tail := ih nextFirst nextBound
    dsimp only
    intro row present
    rcases List.mem_cons.mp present with rfl | later
    · exact ⟨output, step.checked readers (Nat.le_trans started (Nat.le_of_lt (step.input_started bounded)))
        compatible within arrays⟩
    · exact tail row later

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
