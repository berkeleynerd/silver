module

public import Silver.ScalarCallProcedureBodyNative
public import Silver.ProcedurePrefixReadings

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Ordinary
open Compose Predicate ApplicationPackages ProcedureBodyNative

/-- Values exposed to the Main declaration constructor by one execution of
Procedure_Body_At at its original accepted declaration header. -/
@[ext] structure ProcedureReadings where
  locals : ParserState
  bound : ParserState
  ready : ParserState
  result : ApplicationScan

def procedureReadings (calls : Calls) (text : Source) (outer : ParserState) (arguments : Bool) : ProcedureReadings :=
  let i := inputAt text outer arguments
  let s := ((ProcedureBodyNative.Frame.initial calls i).bindInputs).prepare calls
  ⟨s.locals, s.bound, s.ready, (s.ending calls).result⟩

def ProcedureObservations (calls : Calls) (text : Source) (outer : ParserState) (arguments : Bool)
    (locals bound ready : ParserState) (result : ApplicationScan) : Prop :=
  procedureReadings calls text outer arguments = ⟨locals, bound, ready, result⟩

def procedureStart (text : Source) (bound : ParserState) : ParserState :=
  {bound with position := fixedAfter text bound.position "begin" true}

def procedureInitialized (text : Source) (bound ready : ParserState) : Bool :=
  decide ((procedureStart text bound).position < ready.position)

def procedureScan (text : Source) (bound ready : ParserState) : BodyScan :=
  bodyFor ⟨ready, procedureInitialized text bound ready, false⟩ true

def selectedProcedureBody (calls : Calls) (text : Source) (header locals bound ready : ParserState) : ApplicationScan :=
  let ctx := procedureContext ready locals.scalarNames.length
  let scan := procedureScan text bound ready
  let catalog := closedCatalog header
  if procedureInitialized text bound ready then calls.bodyTail text ctx scan .endOnly catalog header.procedures
  else calls.readBody text ctx scan .endOnly catalog header.procedures

def procedureEnding (text : Source) (result : ApplicationScan) : Ending :=
  let first := skipAt text (fixedAfter text result.scan.position "end" true)
  let after := nameAfter text first
  ⟨result, first, after, fixedAfter text after ";" false⟩

private theorem native_reads (calls : Calls) (text : Source) (outer : ParserState) (arguments : Bool) :
    let d := procedureReadings calls text outer arguments
    let h := procedureHeaderFrame text outer arguments
    calls.locals text h arguments (closedCatalog h) = d.locals ∧
      bindInputs text h d.locals = d.bound ∧
      prepareOutputs calls text h (procedureStart text d.bound) d.locals.scalarNames.length (closedCatalog h) = d.ready ∧
      selectedProcedureBody calls text h d.locals d.bound d.ready = d.result := ⟨rfl, rfl, rfl, rfl⟩

theorem ProcedureObservations.equations {calls text outer arguments locals bound ready result}
    (observed : ProcedureObservations calls text outer arguments locals bound ready result) :
    let h := procedureHeaderFrame text outer arguments
    calls.locals text h arguments (closedCatalog h) = locals ∧ bindInputs text (procedureHeaderFrame text outer arguments) locals = bound ∧
      prepareOutputs calls text h (procedureStart text bound) locals.scalarNames.length (closedCatalog h) = ready ∧
      selectedProcedureBody calls text h locals bound ready = result := by
  have read := native_reads calls text outer arguments
  dsimp only at read
  rw [observed] at read
  exact read

theorem ProcedureObservations.ofReads {calls : Calls} {text outer arguments locals bound ready result}
    (initial : let h := procedureHeaderFrame text outer arguments; calls.locals text h arguments (closedCatalog h) = locals)
    (boundAt : bindInputs text (procedureHeaderFrame text outer arguments) locals = bound)
    (outputs : prepareOutputs calls text (procedureHeaderFrame text outer arguments) (procedureStart text bound) locals.scalarNames.length (closedCatalog (procedureHeaderFrame text outer arguments)) = ready)
    (body : selectedProcedureBody calls text (procedureHeaderFrame text outer arguments) locals bound ready = result) :
    ProcedureObservations calls text outer arguments locals bound ready result := by
  let d := procedureReadings calls text outer arguments
  obtain ⟨first, inputs, initialized, scanned⟩ := native_reads calls text outer arguments
  have sameLocals : d.locals = locals := first.symm.trans initial
  have sameBound : d.bound = bound := inputs.symm.trans (by rw [sameLocals, boundAt])
  have sameReady : d.ready = ready := initialized.symm.trans (by rw [sameBound, sameLocals, outputs])
  have sameResult : d.result = result := scanned.symm.trans (by rw [sameLocals, sameBound, sameReady, body])
  exact ProcedureReadings.ext sameLocals sameBound sameReady sameResult

theorem ProcedureObservations.localsRead {calls text outer arguments locals bound ready result}
    (s : ProcedureObservations calls text outer arguments locals bound ready result) :
    let h := procedureHeaderFrame text outer arguments
    calls.locals text h arguments (closedCatalog h) = locals := s.equations.1

theorem ProcedureObservations.inputsBound {calls text outer arguments locals bound ready result}
    (s : ProcedureObservations calls text outer arguments locals bound ready result) :
    bindInputs text (procedureHeaderFrame text outer arguments) locals = bound := s.equations.2.1

theorem ProcedureObservations.outputsRead {calls text outer arguments locals bound ready result}
    (s : ProcedureObservations calls text outer arguments locals bound ready result) :
    prepareOutputs calls text (procedureHeaderFrame text outer arguments) (procedureStart text bound) locals.scalarNames.length (closedCatalog (procedureHeaderFrame text outer arguments)) = ready :=
  s.equations.2.2.1

theorem ProcedureObservations.bodySelected {calls text outer arguments locals bound ready result}
    (s : ProcedureObservations calls text outer arguments locals bound ready result) :
    selectedProcedureBody calls text (procedureHeaderFrame text outer arguments) locals bound ready = result := s.equations.2.2.2

theorem ProcedureObservations.tailSelected {calls text outer arguments locals bound ready result}
    (s : ProcedureObservations calls text outer arguments locals bound ready result)
    (advanced : (procedureStart text bound).position < ready.position) :
    let h := procedureHeaderFrame text outer arguments
    calls.bodyTail text (procedureContext ready locals.scalarNames.length) (procedureScan text bound ready) .endOnly (closedCatalog h) h.procedures = result := by
  simpa [selectedProcedureBody, procedureInitialized, advanced] using s.bodySelected

theorem ProcedureObservations.readSelected {calls text outer arguments locals bound ready result}
    (s : ProcedureObservations calls text outer arguments locals bound ready result)
    (stayed : ready.position ≤ (procedureStart text bound).position) :
    let h := procedureHeaderFrame text outer arguments
    calls.readBody text (procedureContext ready locals.scalarNames.length) (procedureScan text bound ready) .endOnly (closedCatalog h) h.procedures = result := by
  simpa [selectedProcedureBody, procedureInitialized, Nat.not_lt_of_ge stayed] using s.bodySelected

private theorem native_ending {calls text outer arguments} (success : (declaration calls text outer arguments).position ≠ 0) :
    let i := inputAt text outer arguments
    let d := procedureReadings calls text outer arguments
    let ending := procedureEnding text d.result
    d.locals.position ≠ 0 ∧ d.bound.position ≠ 0 ∧ d.ready.position ≠ 0 ∧
      ¬ending.Rejected i ∧ declaration calls text outer arguments = ending.install i := by
  obtain ⟨_, _, _, declared⟩ := declaration_stages success
  obtain ⟨localRead, boundRead, readyRead, close, installed⟩ := ProcedureBodyNative.accepted (declared ▸ success)
  exact ⟨localRead, boundRead, readyRead, close, declared.trans installed⟩

/-- All successful guards, the original end/name/semicolon positions and the
complete installed outer parser state follow from the same observed body scan. -/
theorem ProcedureObservations.successfulEnding {calls text outer arguments locals bound ready result}
    (s : ProcedureObservations calls text outer arguments locals bound ready result) (success : (declaration calls text outer arguments).position ≠ 0) :
    let i := inputAt text outer arguments
    let ending := procedureEnding text result
    locals.position ≠ 0 ∧ bound.position ≠ 0 ∧ ready.position ≠ 0 ∧ result.scan.position ≠ 0 ∧
      ending.first ≠ 0 ∧ ending.first < ending.after ∧ Named.equalName text i.first i.after ending.first ending.after = true ∧
      outer.position < ending.following ∧ declaration calls text outer arguments = ending.install i := by
  have positive := native_ending success
  dsimp only at positive
  rw [s] at positive
  obtain ⟨localRead, boundRead, readyRead, accepted, installed⟩ := positive
  obtain ⟨body, first, after, same, following⟩ := Ending.matched accepted
  exact ⟨localRead, boundRead, readyRead, body, first, after, same, following, installed⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Ordinary
