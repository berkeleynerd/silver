import Silver.Control713

namespace Silver.Dispatch713
open Gaps ReportMatch Defining Compose ScalarFunctions ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed Ordinary ProcedureBodyNative MainWalk Walk705

theorem following {k rows t} (src : Script k rows t) {after : ApplicationPackages.ApplicationScan}
    (entry : after.scan.position = cursor rows 48) :
    (procedureEnding t after).following = cursor rows 51 := by
  have name := src.identifier (i := 49) (w := routineName k) (by cases k <;> rfl)
    (by cases k <;> decide) (by cases k <;> decide)
  change fixedAfter t (nameAfter t (skipAt t (fixedAfter t after.scan.position "end" true))) ";" false = _
  rw [entry, src.token (i := 48) (w := "end") (word := true) rfl (by decide), name]
  exact src.token (i := 50) (w := ";") (word := false) rfl (by decide)

attribute [local irreducible] declaration procedureHeaderFrame

/-- Close the original installed declaration. The successful body and
    the ending are the ones observed at this exact Main step. -/
theorem procedureAfter {k rows} {d : LocalProcedure} (src : Script k rows d.file.prefixBytes)
    {calls s args prior earlier lengths after}
    (native : calls = MainPhysical.procedureCalls d.file)
    (entry : s.position = cursor rows 21) (empty : s.procedures = {})
    (ok : (declaration calls d.file.prefixBytes s args).position ≠ 0)
    (source : ProcedureAt d s args prior earlier (procedureHeaderFrame d.file.prefixBytes s args) lengths after)
    (obs : ProcedureObservations calls d.file.prefixBytes s args d.locals.control d.bound d.ready after) :
    let next := declaration calls d.file.prefixBytes s args
    next.position = cursor rows 51 ∧ next.arrayNames.types = s.arrayNames.types := by
  obtain ⟨tail, layout, original⟩ := src.original
  have parameters := (declaration_stages ok).2.1
  rw [original] at parameters
  obtain ⟨f, bounds, mark, header⟩ := atHeader layout entry empty parameters
  rw [← original] at header
  obtain ⟨stayed, start, body⟩ := bodyEntry layout original source header
  obtain ⟨_, _, _, valid, _, _, _, _, installed⟩ := obs.successfulEnding ok
  have notAdvanced : d.ready.position ≤ (procedureStart d.file.prefixBytes d.bound).position :=
    Nat.le_of_eq (congrArg ParserState.position stayed)
  have read := obs.readSelected notAdvanced
  rw [native] at read
  let h := procedureHeaderFrame d.file.prefixBytes s args
  let scan := procedureScan d.file.prefixBytes d.bound d.ready
  have scanned : ClosedPhysical.procedureBodyScan d.file true d.file.prefixBytes d.context scan
      .endOnly (closedCatalog h) h.procedures = after := read
  have success := scanned.symm ▸ valid
  have exit := scanEnd src mark body (scan := scan) start (closedCatalog h) h.procedures success
  rw [scanned] at exit
  dsimp only
  rw [installed]
  exact ⟨following src exit, rfl⟩

theorem procedureStep {p : MainWalk.Program} {s m row checks k rows}
    (src : Script k rows p.file.prefixBytes) (native : p.procedure = MainPhysical.procedureCalls p.file)
    (entry : s.parser.position = cursor rows 21) (empty : s.parser.procedures = {})
    (tagged : tag (p.choose s) = some .procedure) (step : Step p s m row checks) :
    m.parser.position = cursor rows 51 ∧ m.parser.arrayNames.types = s.parser.arrayNames.types ∧
      m = {s with
        parser := declaration p.procedure p.file.prefixBytes s.parser p.arguments
        procedures := m.procedures} := by
  cases step with
  | procedure d file choice source obs =>
    obtain ⟨eq, ok⟩ := MainDispatch.choose_source choice
    have original : Script k rows d.file.prefixBytes := file.symm ▸ src
    have callback : p.procedure = MainPhysical.procedureCalls d.file := by rw [file, native]
    have chosen := eq
    rw [← file] at eq
    have valid := eq ▸ ok
    have endAt := procedureAfter original callback entry empty valid source obs
    refine ⟨?_, ?_, ?_⟩
    · exact (congrArg ParserState.position eq).trans endAt.1
    · exact (congrArg (fun a : ParserState => a.arrayNames.types) eq).trans endAt.2
    · dsimp only
      rw [chosen]
  | @typeDecl kind _ choice =>
    rw [choice] at tagged
    cases kind <;> simp [tag] at tagged
  | object _ choice | ordinary _ _ choice _ _ | expression _ choice =>
    rw [choice] at tagged
    simp [tag] at tagged

end Silver.Dispatch713
