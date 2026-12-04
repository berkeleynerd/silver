module

public import Silver.ScalarInitializerMainChoices
public import Silver.ScalarCallLocalProcedure
public import Silver.ScalarCallProcedureObservations
public import Silver.ScalarCallSourceObligations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainDispatch
open Occurrence Predicate Compose ExpressionFunctions
open Occurrence.Mixed

theorem ordinaryFunction_stores {file : OriginalFile} {ctx outer facts arguments calls}
    (start : StoredPrefix file ctx outer facts)
    (ordinary : fixedAfter file.prefixBytes (functionHeaderFrame file.prefixBytes outer arguments).position "(" false = 0)
    (success : (FunctionBodyNative.declaration calls file.prefixBytes outer arguments).position ≠ 0) :
    let next := FunctionBodyNative.declaration calls file.prefixBytes outer arguments
    outer.position < next.position ∧ next.position ≤ file.prefixBytes.length + 1 ∧
      StoredPrefix file ctx next facts := by
  obtain ⟨_, _, _, _, entered⟩ := FunctionBodyNative.declaration_stages success
  rw [entered] at success ⊢
  obtain ⟨_, _, _, advances, installed⟩ := FunctionBodyNative.ordinary_installed ordinary success
  rw [installed]
  exact ⟨advances, fixedAfter_result_bound _ _ ";" false (by decide),
    start.sameObjects ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ start.subtypes start.arrays.environment.1⟩

private theorem procedureFooter_stores {file : OriginalFile} {ctx outer facts arguments}
    (start : StoredPrefix file ctx outer facts) (result : ApplicationPackages.ApplicationScan)
    (progress : outer.position < (Ordinary.procedureEnding file.prefixBytes result).following) :
    let ending := Ordinary.procedureEnding file.prefixBytes result
    let next := ending.install (ProcedureBodyNative.inputAt file.prefixBytes outer arguments)
    outer.position < next.position ∧ next.position ≤ file.prefixBytes.length + 1 ∧
      StoredPrefix file ctx next facts :=
  ⟨progress, fixedAfter_result_bound _ _ ";" false (by decide),
    start.sameObjects ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ start.subtypes start.arrays.environment.1⟩

theorem procedure_stores {file : OriginalFile} {ctx outer facts arguments calls}
    (start : StoredPrefix file ctx outer facts)
    (success : (ProcedureBodyNative.declaration calls file.prefixBytes outer arguments).position ≠ 0) :
    let next := ProcedureBodyNative.declaration calls file.prefixBytes outer arguments
    outer.position < next.position ∧ next.position ≤ file.prefixBytes.length + 1 ∧
      StoredPrefix file ctx next facts := by
  let read := Ordinary.procedureReadings calls file.prefixBytes outer arguments
  have seen : Ordinary.ProcedureObservations calls file.prefixBytes outer arguments
      read.locals read.bound read.ready read.result := rfl
  obtain ⟨_, _, _, _, _, _, _, progress, installed⟩ := seen.successfulEnding success
  rw [installed]
  exact procedureFooter_stores (arguments := arguments) start read.result progress

noncomputable def functionChecks (d : Ordinary.LocalFunction) (arguments : Bool)
    (header : ParserState) (prior : Prefix) : Option (List Predicate.Check) := do
  let initial ← d.initializerChecks arguments header prior
  let body ← d.tail.check d.context localLayout ((Ordinary.closedPrefix prior).bodies emptyFrame) (d.context.flow d.start.scan.facts)
    (RoutineReturn.domain d.resultType)
  return initial ++ body.map .path

noncomputable def procedureChecks (d : Ordinary.LocalProcedure) (arguments : Bool)
    (header : ParserState) (prior : Prefix) : Option (List Predicate.Check) := do
  let initial ← d.initializerChecks arguments header prior
  let body ← d.bodyCheck prior
  let outputs := OutputPrefix.schemas d.inputStart d.locals.control.scalarNames.length
    ((Ordinary.closedPrefix prior).bodies emptyFrame) d.outputs
  return initial ++ (outputs ++ body.obligations).map .path

def Discharged (checks : Option (List Predicate.Check)) : Prop :=
  ∃ raw, checks = some raw ∧ ∀ check ∈ raw, check.InFragment

private theorem checkedAppend {initial : List Predicate.Check} {body : List Obligation}
    (first : ∀ check ∈ initial, check.InFragment) (rest : discharged body = true) :
    ∀ check ∈ initial ++ body.map Predicate.Check.path, check.InFragment := by
  intro check member
  rcases List.mem_append.mp member with earlier | later
  · exact first check earlier
  · obtain ⟨obligation, present, rfl⟩ := List.mem_map.mp later
    exact List.all_eq_true.mp rest obligation present

theorem functionChecks_discharged {d outer arguments prior header lengths after}
    (source : Ordinary.LocalAt d outer arguments prior header lengths after)
    {schema : Packages.StateSchema} (safe : prior.Valid schema) :
    Discharged (functionChecks d arguments header prior) := by
  obtain ⟨initial, body, readInitial, initialOk, readBody, bodyOk⟩ := source.checked safe
  exact ⟨_, by rw [functionChecks, readInitial, readBody]; rfl, checkedAppend initialOk bodyOk⟩

theorem procedureChecks_discharged {d outer arguments prior earlier header lengths after}
    (source : Ordinary.ProcedureAt d outer arguments prior earlier header lengths after)
    {schema : Packages.StateSchema} (safe : prior.Valid schema) :
    Discharged (procedureChecks d arguments header prior) := by
  obtain ⟨initial, body, readInitial, initialOk, readBody, bodyOk⟩ := source.checked safe
  exact ⟨_, by rw [procedureChecks, readInitial, readBody]; rfl, checkedAppend initialOk bodyOk⟩

def expressionBody (file : OriginalFile) (outer : ParserState) (arguments : Bool) (prior : Prefix)
    (body : CheckedBody) : Occurrence.Body :=
  let header := functionHeaderFrame file.prefixBytes outer arguments
  localBody header.firstParameter (localSignature file.prefixBytes outer arguments) body.result prior.closed

def expressionChecks (file : OriginalFile) (outer : ParserState) (arguments : Bool) (prior : Prefix)
    (body : CheckedBody) : List Predicate.Check :=
  let header := functionHeaderFrame file.prefixBytes outer arguments
  let ctx := boundContext header (parameterFrame file.prefixBytes header)
  body.result.checks (callerAt ctx) prior.closed (initialFlow ctx) (localSignature file.prefixBytes outer arguments).result

/-- An original expression declaration appends its source body, checks it
even when unused, and leaves the outer object stores intact. -/
theorem expressionStep {file : OriginalFile} {ctx outer facts arguments prior body}
    {grammars : ParseContext → Visibility.Catalog → ExpressionFunctions.Readers file.prefixBytes}
    (valid : Expressions.ValidState file.prefixBytes outer) (started : file.first ≤ outer.position)
    (original : let frame := functionHeaderFrame file.prefixBytes outer arguments
      let c := boundContext frame (parameterFrame file.prefixBytes frame)
      (grammars c (localCatalog frame)).Original (callerAt c))
    (safe : Prefix.Valid prior ctx.schema) (stored : StoredPrefix file ctx outer facts)
    (accepted : readLocal file grammars outer arguments prior.closed = some body) :
    let next := finishLocal file.prefixBytes outer arguments body.after
    outer.position < next.position ∧ next.position ≤ file.prefixBytes.length + 1 ∧
      StoredPrefix file ctx next facts ∧ (prior.appendLocal (expressionBody file outer arguments prior body)).Valid ctx.schema ∧
      Discharged (some (expressionChecks file outer arguments prior body)) := by
  obtain ⟨_, _, _, advance, ⟨_, _, spelling⟩, sound⟩ := readLocal_sound valid started original
    (fun _ => rfl) (fun _ _ found => Prefix.closed_sound safe found) accepted
  refine ⟨advance, spelling.extent.2.2, stored.sameObjects ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ stored.subtypes
    stored.arrays.environment.1, prior.appendLocal_valid safe sound (fun _ _ _ => rfl), _, rfl, ?_⟩
  intro check member
  obtain ⟨obligation, present, rfl⟩ := List.mem_map.mp member
  exact List.all_eq_true.mp (readLocal_obligations accepted) obligation present

end Silver.ScalarFunctions.Initializers.MainDispatch
