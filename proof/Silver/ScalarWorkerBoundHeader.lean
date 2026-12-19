module

public import Silver.ScalarWorkerBoundParameters

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.DeclarationOrder
open Compose Compose.Expressions PackageBindings ApplicationPackageNames ApplicationPackageObjectRows
open ApplicationPackageDeclarations

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The signature reader appends one declaration and its formals.
The previous table entries keep their original offsets. -/
structure Added (previous : Metadata) (lower : Nat) (result : SignatureResult) (item : Routine) : Prop where
  rows : result.info.routines = previous.routines ++ [item]
  params : previous.parameters <+: result.info.parameters
  start : lower ≤ item.specFirst
  stop : item.specAfter = result.header.position
  single : item.count = 1 →
    Window result.info.parameters item.formalFirst item.specName.after item.specAfter

def Result (previous : Metadata) (lower : Nat) (r : SignatureResult) : Prop :=
  r.header.position ≠ 0 → ∃ item, Added previous lower r item

private def Begun (text : Source) (previous : Metadata) (lower : Nat) : SignatureStart → Prop
  | .returned result => result.header.position = 0
  | .ready s | .loop s => Current text previous lower s.header.position s

private theorem start_body (text : Source) (outer : ParserState) (info : Metadata) (first last : Nat)
    (item : Routine) (live : item.specFirst ≠ 0) (position : item.specFirst = skipAt text outer.position)
    (named : item.specName.after = last) (hi : last ≤ text.length + 1) :
    Begun text info outer.position
      (startSignatureBody modelSignatureCalls text outer info first last (info.routines.length + 1) item 0) := by
  have initial : Progress text info outer.position last info item 0 0 :=
    ⟨rfl, ⟨[], by simp⟩, live, position, Nat.le_of_eq named, hi, by simp⟩
  dsimp only [startSignatureBody]
  split
  · exact initial
  · rename_i opened
    have window := fixed_window (by decide) (show fixedAfter text last "(" false ≠ 0 from opened)
    exact initial.advance (Nat.le_of_lt window.1) window.2

private theorem start (fresh) (text : Source) (outer : ParserState) (info : Metadata) :
    Begun text info outer.position (signatureStart {modelSignatureCalls with fresh} text outer info false) := by
  let calls := {modelSignatureCalls with fresh}
  let original := skipAt text outer.position
  let fn := tokenAfter text outer.position (.word "function")
  let proc := procedureOrEntry tokenAfter text outer.position
  let first := skipAt text (if fn ≠ 0 then fn else proc)
  let last := nameAfter text first
  let invalid := original = 0 ∨ (fn = 0 ∧ proc = 0) ∨ first = 0 ∨ last ≤ first
  let item : Routine :=
    {kind := if fn ≠ 0 then .function else .procedure, specName := ⟨first,last⟩, specFirst := original}
  change Begun text info outer.position
    (if invalid then .returned (rejectedSignature info)
     else if decide (info.routines.length = maxRoutines) || !fresh text info ⟨first,last⟩ then
       .returned (rejectedSignature info)
     else startSignatureBody calls text outer info first last (info.routines.length + 1) item 0)
  split
  · rfl
  · rename_i entered
    split
    · rfl
    · exact start_body text outer info first last item (not_or.mp entered).1 rfl rfl (model_name_valid text _)

private theorem same_step (calls : SignatureCalls) (fresh) (text : Source) (s : SignatureState) :
    signatureStep {calls with fresh} text false s = signatureStep calls text false s := by
  simp only [signatureStep, readFormalName, readFormalType, storeFormal, finishFormal, duplicateFormal]

private theorem same_finish (calls : SignatureCalls) (fresh) (text : Source) (outer : ParserState)
    (s : SignatureState) : finishSignature {calls with fresh} text outer false s =
      finishSignature calls text outer false s := by
  simp only [finishSignature]

private def Exit (text : Source) (previous : Metadata) (lower : Nat) : SignatureExit → Prop
  | .returned result => result.header.position = 0
  | .ready s => Current text previous lower s.header.position s

private theorem loop {fresh text previous lower s result}
    (run : SignatureLoop {modelSignatureCalls with fresh} text false s result)
    (prior : Current text previous lower s.header.position s) : Exit text previous lower result := by
  induction run with
  | returned step =>
    have one := iteration _ _ _ _ prior
    rw [same_step] at step
    rwa [step] at one
  | ready step =>
    have one := iteration _ _ _ _ prior
    rw [same_step] at step
    rwa [step] at one
  | next step _ ih =>
    have one := iteration _ _ _ _ prior
    rw [same_step] at step
    rw [step] at one
    exact ih one

private theorem footer (text : Source) (previous : Metadata) (outer : ParserState)
    (state : SignatureState) (prior : Current text previous outer.position state.header.position state)
    (item : Routine) (pos : Nat) (later : state.header.position ≤ pos)
    (first : item.specFirst = state.item.specFirst)
    (name : item.specName = state.item.specName)
    (formal : item.formalFirst = state.formalStart) (count : item.count = state.formalCount)
    (advanced : outer.position < fixedAfter text pos ";" false) :
    let following := fixedAfter text pos ";" false
    Result previous outer.position
      ⟨{state.info with routines := state.info.routines ++ [{item with specAfter := following}]},
        {state.header with position := following}⟩ := by
  intro following live
  have window := fixed_window (by decide) (show fixedAfter text pos ";" false ≠ 0 from live)
  have lower := skipAt_advances text outer.position (Nat.le_trans (Nat.le_of_lt advanced) window.2)
    (prior.origin ▸ prior.live)
  refine ⟨{item with specAfter := following}, ?_, prior.params, ?_, rfl, ?_⟩
  · change state.info.routines ++ _ = previous.routines ++ _
    rw [prior.routines]
  · change outer.position ≤ item.specFirst
    rw [first, prior.origin]
    exact lower
  · intro single
    change Window state.info.parameters item.formalFirst item.specName.after following
    rw [formal, name]
    exact (prior.one (count.symm.trans single)).widen (Nat.le_trans later (Nat.le_of_lt window.1))

private theorem return_mark {text : Source} {frame : ParserState} {info : Metadata}
    (mark : (packageTypeAt text frame info (fixedAfter text frame.position "return" true)).after ≠ 0) :
    frame.position ≤ (packageTypeAt text frame info (fixedAfter text frame.position "return" true)).after := by
  have keyword : fixedAfter text frame.position "return" true ≠ 0 := by
    intro absent
    simp [absent, packageTypeAt, skipAt, nameAfter, PackageBindings.validName] at mark
  have parsed := fixed_window (by decide) keyword
  exact Nat.le_of_lt (Nat.lt_trans parsed.1 (type_window parsed.2 mark).1)

private theorem finish (text : Source) (previous : Metadata) (outer : ParserState) (state : SignatureState)
    (prior : Current text previous outer.position state.header.position state) :
    Result previous outer.position (finishSignature modelSignatureCalls text outer false state) := by
  let item := {state.item with count := state.formalCount, formalFirst := state.formalStart}
  let mark := packageTypeAt text state.header state.info (fixedAfter text state.header.position "return" true)
  cases kind : state.item.kind with
  | procedure =>
    simp [finishSignature, kind, afterBarrier]
    split
    · exact fun h => (h rfl).elim
    · rename_i ok
      exact footer text previous outer state prior {item with kind := .procedure} _ (Nat.le_refl _) rfl rfl rfl rfl
        (Nat.lt_of_not_ge (not_or.mp ok).1)
  | function =>
    simp [finishSignature, kind, afterBarrier]
    split
    · exact fun h => (h rfl).elim
    · rename_i typed
      split
      · exact fun h => (h rfl).elim
      · rename_i ok
        let written :=
          {item with
            kind := .function
            resultKind := mark.kind
            resultBounds := mark.bounds
            resultTypeIdentity := mark.identity
            specResultName := mark.name}
        exact footer text previous outer state prior written mark.after
          (return_mark (text := text) (frame := state.header) (info := state.info) typed)
          rfl rfl rfl rfl (Nat.lt_of_not_ge (not_or.mp ok).1)

/-- Both declaration readers use the same loop. Their distinct freshness
predicates only affect the initial rejection branch. -/
theorem signature {fresh text outer info result}
    (read : SignatureExec {modelSignatureCalls with fresh} text outer info false result) :
    Result info outer.position result := by
  have entered := start fresh text outer info
  unfold SignatureExec at read
  cases branch : signatureStart {modelSignatureCalls with fresh} text outer info false with
  | returned failed =>
    rw [branch] at entered read
    subst result
    exact fun h => (h entered).elim
  | ready s =>
    rw [branch] at entered read
    subst result
    rw [same_finish]
    exact finish _ _ _ _ entered
  | loop s =>
    rw [branch] at entered read
    obtain ⟨exit, ran, rfl⟩ := read
    have stopped := loop ran entered
    cases exit with
    | returned failed => exact fun h => (h stopped).elim
    | ready last =>
      dsimp only
      rw [same_finish]
      exact finish _ _ _ _ stopped

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.DeclarationOrder
