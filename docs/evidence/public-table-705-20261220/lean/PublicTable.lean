import Silver.LayoutLexical
import Silver.ScalarWorkerSingleEndpoint
import Silver.ProcedureDeclarationHighSourceChecks

namespace Silver.PublicTable
open Compose ScalarFunctions ScalarFunctions.Initializers.MainPhysical
open ScalarFunctions.Occurrence.Mixed

theorem no_export {native text result} (contracts : Single.PublicContracts native text result)
    (rejected : result.accepts = false) : result.procedures = {} := by
  have miss := contracts.accepts.symm.trans rejected
  have both : (native.formResult text .direct).state.position = 0 ∧
      (native.formResult text .argument).state.position = 0 := by
    simpa [Predicate.Outer.memberBody, Predicate.Outer.MembershipBody.eval,
      Predicate.allForms] using miss
  rw [contracts.procedures]
  simp only [Single.MetadataSelector.eval, Single.metadataSelector, both.1, both.2]
  rfl

theorem public_table (lib : ConditionNative.Reached.PhysicalLibrary) (text : Source) :
    let result := WorkerScanner.singleResults lib.toPhysicalWorkers text
    (result.accepts = false → result.procedures = {}) ∧
    (result.accepts = true → ∃ reading : Single.SelectedCompilation withinWorkBudget text result,
      reading.SourceAssurance ∧
      result.procedures = (singleDeclarations text reading.form).control.procedures ∧
      result.procedures = reading.main.final.parser.procedures) := by
  rw [WorkerScanner.single_results]
  exact ⟨no_export (Single.physicalContracts text), fun ok => by
    obtain ⟨r, assurance⟩ := Single.admitted_execution ok
    exact ⟨r, assurance, r.selection.procedures, r.procedures⟩⟩

theorem checked_sources :
    Single.MetadataChecked Source.outputSpecTokens Source.outputBodyTokens ∧
    ProcedureDeclarationNative.HighSourceChecks.CurrentChecked Source.outputBodyTokens :=
  ⟨Single.actual_selected_compile.2.2.1, ProcedureDeclarationHighSourceChecks.checked_source⟩

open ProcedureBodyNative in
theorem installed {calls text state args}
    (ok : (declaration calls text state args).position ≠ 0) :
    let frame := procedureHeaderFrame text state args
    ∃ effects, (declaration calls text state args).procedures =
      ProcedureBindings.append frame.procedures
        ⟨procedureNameFirst text state, procedureNameAfter text state,
         frame.firstProcedureParameter, procedureFormalCount frame, effects⟩ := by
  obtain ⟨_, _, _, eq⟩ := declaration_stages ok
  obtain ⟨_, _, _, _, install⟩ := ProcedureBodyNative.accepted (eq ▸ ok)
  rw [eq, install]
  exact ⟨_, rfl⟩

/-- The first parameter closes the list. Derive the actual append and
    in-out mode using the successful raw header, including its rejection test. -/
theorem one_parameter {text : Source} {state : ParserState} {args : Bool}
    {first after colon inEnd outEnd : Nat}
    (success : (procedureParametersAt text state args).position ≠ 0)
    (start : skipAt text state.position = first)
    (nameEnd : nameAfter text first = after)
    (colonRead : fixedAfter text after ":" false = colon)
    (inRead : fixedAfter text colon "in" true = inEnd) (inPos : inEnd ≠ 0)
    (outRead : fixedAfter text inEnd "out" true = outEnd) (outPos : outEnd ≠ 0)
    (close : (formalTypeAt text state outEnd).after = 0 ∨
      fixedAfter text (formalTypeAt text state outEnd).after ")" false ≠ 0) :
    let value := formalTypeAt text state outEnd
    let parsed := procedureParametersAt text state args
    parsed.firstProcedureParameter = state.firstProcedureParameter ∧
    parsed.procedures = ProcedureBindings.appendFormal state.procedures
      ⟨first, after, value.kind, value.bounds, .inputOutput, value.typeId⟩ := by
  let step := procedureParameterStep text state args
  let value := formalTypeAt text state outEnd
  have cases : step.state.position = 0 ∨ step.closed = true ∧
      step.state.firstProcedureParameter = state.firstProcedureParameter ∧
      step.state.procedures = ProcedureBindings.appendFormal state.procedures
        ⟨first, after, value.kind, value.bounds, .inputOutput, value.typeId⟩ := by
    rcases close with absent | close
    · simp [step, procedureParameterStep, start, nameEnd, colonRead, inRead, inPos,
        outRead, outPos, absent, invalidState]
    · simp only [step, procedureParameterStep, start, nameEnd, colonRead, inRead, ite_eq_right inPos,
        outRead, ite_eq_left outPos, ite_eq_right outPos, ite_eq_left close]
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, rfl, rfl⟩
  rw [procedureParametersAt, procedureParametersModel] at success
  have positive : step.state.position ≠ 0 := by
    intro zero
    rw [ite_eq_left zero] at success
    exact success rfl
  obtain ⟨closed, fields⟩ := cases.resolve_left positive
  dsimp only
  rw [procedureParametersAt, procedureParametersModel, ite_eq_right positive, ite_eq_left closed]
  exact fields

end Silver.PublicTable
