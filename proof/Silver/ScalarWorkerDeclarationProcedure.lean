module

public import Silver.ScalarWorkerDeclarationRoutineFrames
public import Silver.ScalarWorkerClosedScanner

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ExpressionFunctions MainWalk ConditionNative.Reached

private theorem procedureRun (native original : ProcedureBodyNative.Calls) (input : ProcedureBodyNative.Input)
    (same : ProcedureBodyNative.Frame.initial native input = ProcedureBodyNative.Frame.initial original input)
    (outputs : let init := ProcedureBodyNative.Frame.initial original input
      init.locals.position ≠ 0 → init.bindInputs.bound.position ≠ 0 →
        init.bindInputs.prepare native = init.bindInputs.prepare original)
    (body : let init := ProcedureBodyNative.Frame.initial original input
      let ready := init.bindInputs.prepare original
      init.locals.position ≠ 0 → init.bindInputs.bound.position ≠ 0 → ready.ready.position ≠ 0 →
        ready.ending native = ready.ending original) :
    ProcedureBodyNative.run native input = ProcedureBodyNative.run original input := by
  let init := ProcedureBodyNative.Frame.initial original input
  let bound := init.bindInputs
  let ready := bound.prepare original
  rw [ProcedureBodyNative.run_equation, ProcedureBodyNative.run_equation]
  rw [same]
  by_cases failed : init.locals.position = 0
  · exact (ite_eq_left failed).trans (ite_eq_left failed).symm
  rw [ite_eq_right failed, ite_eq_right failed]
  by_cases bad : bound.bound.position = 0
  · exact (ite_eq_left bad).trans (ite_eq_left bad).symm
  rw [ite_eq_right bad, ite_eq_right bad, outputs failed bad]
  by_cases rejected : ready.ready.position = 0
  · exact (ite_eq_left rejected).trans (ite_eq_left rejected).symm
  rw [ite_eq_right rejected, ite_eq_right rejected, body failed bad rejected]

private theorem ending_eq (native original : ProcedureBodyNative.Calls) (s : ProcedureBodyNative.Frame)
    (tail : native.bodyTail s.input.text s.context s.scan .endOnly s.catalog s.input.frame.procedures =
      original.bodyTail s.input.text s.context s.scan .endOnly s.catalog s.input.frame.procedures)
    (body : native.readBody s.input.text s.context s.scan .endOnly s.catalog s.input.frame.procedures =
      original.readBody s.input.text s.context s.scan .endOnly s.catalog s.input.frame.procedures) :
    s.ending native = s.ending original := by
  simp only [ProcedureBodyNative.Frame.ending, tail, body]

attribute [local irreducible] ProcedureBodyNative.run ClosedPhysical.locals ClosedPhysical.outputs ClosedPhysical.body

/-- Procedure_Declaration_At tries the actual locals, input bindings,
output formals and selected statement reader in source order. Later rejection
preserves each attempted call's entry frame and complete parser result. -/
theorem procedureAtCursor (lib : PhysicalLibrary) {file : OriginalFile} {outer : ParserState} (arguments : Bool)
    (valid : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (parser : Expressions.ValidState file.prefixBytes outer) (first : file.first ≤ outer.position)
    (prior : Prefix) {schema : Packages.StateSchema} (safe : prior.Valid schema) (matched : prior.Matches outer) :
    ProcedureBodyNative.declaration (procedures lib.toPhysicalWorkers (closedBody lib.toPhysicalWorkers) file)
        file.prefixBytes outer arguments =
      ProcedureBodyNative.declaration (procedureCalls file) file.prefixBytes outer arguments := by
  let t := file.prefixBytes
  let h := procedureHeaderFrame t outer arguments
  let cat := ProcedureBodyNative.closedCatalog h
  let native := procedures lib.toPhysicalWorkers (closedBody lib.toPhysicalWorkers) file
  let original := procedureCalls file
  let input := ProcedureBodyNative.inputAt t outer arguments
  rw [ProcedureBodyNative.declaration_at, ProcedureBodyNative.declaration_at]
  by_cases rejected : procedureHeaderRejected t outer arguments
  · exact (ite_eq_left rejected).trans (ite_eq_left rejected).symm
  rw [ite_eq_right rejected, ite_eq_right rejected]
  by_cases noParameters : (procedureHeaderParameters t outer arguments).position = 0
  · exact (ite_eq_left noParameters).trans (ite_eq_left noParameters).symm
  rw [ite_eq_right noParameters, ite_eq_right noParameters]
  by_cases stopped : h.position = 0 ∨ !ProcedureBodyNative.writable t outer arguments
  · exact (ite_eq_left stopped).trans (ite_eq_left stopped).symm
  rw [ite_eq_right stopped, ite_eq_right stopped]
  have header := procedureHeader_ready_from_checks parser rejected noParameters
  have parsed : ClosedHeaderAt t outer arguments true h := .procedure noParameters
  have start : file.first ≤ h.position :=
    Nat.le_trans first (Nat.le_of_lt (ClosedPhysical.procedureHeaderAdvances rejected noParameters (fun z => stopped (.inl z))))
  have installed := ClosedPhysical.procedureHeader_matches matched header
  have localEq : native.locals t h arguments cat = original.locals t h arguments cat :=
    closedLocals_eq lib parsed valid legal parser header.valid start prior safe installed
  let init := ProcedureBodyNative.Frame.initial original input
  let bound := init.bindInputs
  let entered := Ordinary.procedureStart t bound.bound
  let count := init.locals.scalarNames.length
  let ready := bound.prepare original
  have formals := RoutineCatalogNative.procedure_formals_typed legal header.valid
  have frames (localsPos : init.locals.position ≠ 0) (boundPos : bound.bound.position ≠ 0) :
      ClosedPhysical.StatementFrame file entered count ∧ 0 < entered.firstProcedureParameter := by
    obtain ⟨rows, scanned, same, _⟩ := ClosedPhysical.locals_original parsed valid parser start prior safe installed localsPos
    change ClosedPhysical.locals file t h arguments cat = rows.control at same
    change (procedureInputFrame t (ClosedPhysical.locals file t h arguments cat)).position ≠ 0 at boundPos
    rw [same] at boundPos
    let final := procedureInputFrame t rows.control
    have binds : ProcedureInputFramesAt rows.control rows.control.firstProcedureParameter final :=
      procedureInputFrames_reading boundPos
    have source := readStoredObjects_source scanned
    have fields := (parsed.bodyRanges source).fields
    change ClosedPhysical.StatementFrame file (Ordinary.procedureStart t (procedureInputFrame t (ClosedPhysical.locals file t h arguments cat)))
      (ClosedPhysical.locals file t h arguments cat).scalarNames.length ∧
      0 < (procedureInputFrame t (ClosedPhysical.locals file t h arguments cat)).firstProcedureParameter
    rw [same]
    refine ⟨ClosedPhysical.procedureStatementFrame header parsed start source binds, ?_⟩
    have atRows := congrArg ParserState.firstProcedureParameter binds.fields
    have atHeader := congrArg ParserState.firstProcedureParameter fields
    have sameFirst : final.firstProcedureParameter = h.firstProcedureParameter := atRows.trans atHeader
    exact sameFirst ▸ header.firstPositive
  apply procedureRun native original input
  · exact congrArg (fun locals => (⟨input, cat, locals, invalidState, invalidState, invalidState⟩ : ProcedureBodyNative.Frame)) localEq
  · change init.locals.position ≠ 0 → bound.bound.position ≠ 0 → bound.prepare native = bound.prepare original
    intro localsPos boundPos
    have frame := (frames localsPos boundPos).1
    have same := outputsAtFrame lib valid legal frame (cat := cat) rfl header.valid.functions
      header.valid.2.2.2.2.2.2.2.1 formals
    exact congrArg (fun result => {bound with start := entered, ready := result}) same
  · change init.locals.position ≠ 0 → bound.bound.position ≠ 0 → ready.ready.position ≠ 0 →
      ready.ending native = ready.ending original
    intro localsPos boundPos positive
    obtain ⟨entry, formal⟩ := frames localsPos boundPos
    obtain ⟨_, source⟩ := ClosedPhysical.outputs_original (file := file) (frame := entered) (count := count)
      (catalog := cat) (semantic := CatalogDeclarations.lookup cat entered.arrayNames.types) (fun _ => rfl) positive
    have finished : ClosedPhysical.StatementFrame file ready.ready count := ClosedPhysical.outputFrame source entry formal
    have bodyEq (required : Bool) := closed_body finished lib valid legal (cat := cat) rfl rfl header.valid.functions
      header.valid.2.2.2.2.2.2.2.1 formals header.valid.procedures ready.initialized required .endOnly
    exact ending_eq native original ready (bodyEq false) (bodyEq true)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
